import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s37549 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473717) (lf 1044939577490210842) (lf 155653)) (node (lf 87421577519247) (lf 1035940071326973957) (lf 87421577519247) (lf 87421577519247)) (node (lf 56630151012419) (lf 9298194940028278063156) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870067985174806694) (lf 16845881532) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646737) (lf 3514795) (lf 999895885439959078) (lf 1646737)) (node (lf 8486285992611741450374) (lf 1134993975837818910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947084) (lf 9371981919621785370682) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 999877191997177868) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 963857190736281630) (lf 140752388030520) (lf 11879456909)) (node (lf 131403384938639) (lf 1144009971319816236) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 1022399588314824718) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 1153018271159943182) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877015) (lf 98965106638900) (lf 140752388227152) (lf 14563877015)) (node (lf 101716906541208) (lf 1135002771930923054) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126021967331868874) (lf 1022425977802244128) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3482023) (lf 7305631311597431685142) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597573) (lf 3375425) (lf 855785095008026656) (lf 1597573)) (node (lf 1318945) (lf 1144027563976278094) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1135019264605519926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241449) (lf 15235530942) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624270987) (lf 3260777) (lf 140750240399398) (lf 13624270987)) (node (lf 11879653543) (lf 9371756724247253647390) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 9371981929517390020684) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936113) (lf 1153022669072302092) (lf 17248936113) (lf 17248936113))) (node (node (lf 12013756563) (lf 102263641554988) (lf 114361826508880) (lf 12013756563)) (node (lf 1466419) (lf 139646432886828) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 140747018821646) (lf 1761367) (lf 1761367)) (node (lf 17248755897) (lf 999917874062229518) (lf 17248755897) (lf 17248755897))) (node (node (lf 12550660251) (lf 1144013269854748679) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 9298086850338686091310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976598687) (lf 1022425978070679588) (lf 122609976598687) (lf 122609976598687)) (node (lf 3162383) (lf 999895884366217238) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155205) (lf 3342663) (lf 999907979665391648) (lf 1155205)) (node (lf 12013887651) (lf 1035947770123173978) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 1144034160575987766) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 138003609075782) (lf 1941731) (lf 1941731))) (node (node (lf 81604190059559036492267526) (lf 3219847) (lf 122058408591408) (lf 81604190059559036492267526)) (node (lf 11745452195) (lf 9297996769550045495326) (lf 11745452195) (lf 11745452195)) (node (lf 131406606491847) (lf 9371981935014948159574) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153052362061512880) (lf 140746884349964) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1237015) (lf 126452763508780) (lf 140750777466950) (lf 1237015)) (node (lf 11363446580124630417428) (lf 981897974504865836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976631447) (lf 1022401787874983958) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072701) (lf 999890386673778708) (lf 2072701) (lf 2072701))) (node (node (lf 12684894363) (lf 138547391594550) (lf 12684894363) (lf 12684894363)) (node (lf 139650795946142) (lf 981883680853508148) (lf 139650795946142) (lf 139650795946142)) (node (lf 827491) (lf 1022431475763118118) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 7969885235038023893014) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335889) (lf 3211609) (lf 7305739405685070168100) (lf 335889)) (node (lf 1026919682161262724) (lf 1135033558861054054) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758980235) (lf 8486430117691059191866) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 140752723837016) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 112159246352389) (lf 103366441795640) (lf 1187857)) (node (lf 26941189316623) (lf 8412697169198452523038) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 1022407284762116108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 6125039686479826386958) (lf 2023603) (lf 2023603))) (node (node (lf 963857191877664902) (lf 927837189676056622) (lf 1153035866970128452) (lf 963857191877664902)) (node (lf 846776247694688404) (lf 1135033558256893996) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564384969) (lf 124807187480602) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884832141422) (lf 999913476418306068) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 18144022454287) (lf 1035930177802911802) (lf 18144022454287) (lf 18144022454287)) (node (lf 11953832472922519257092) (lf 9298077846437966217268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1062977070778040484) (lf 1044959919931719728) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3309863) (lf 7674566195271317061658) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286727) (lf 3424567) (lf 122056126201882) (lf 286727)) (node (lf 122606218076303) (lf 1144026463994478597) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217821732469624815622) (lf 927843783054671926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 124808529936464) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793767374980) (lf 3424613) (lf 999900283486535718) (lf 7379454317793767374980)) (node (lf 1384489) (lf 7895990176750040891422) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 9298086866831360507980) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958095) (lf 999880490532110348) (lf 1958095) (lf 1958095))) (node (node (lf 14027202705) (lf 1026907585519583262) (lf 118760008024152) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 981883680853491756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 1022413881966198798) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 122058408312846) (lf 2023639) (lf 2023639))) (node (node (lf 12416458905) (lf 927840488345157684) (lf 127558247841884) (lf 12416458905)) (node (lf 1414197357163462682) (lf 7896044228741662457902) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 9224371956382669815962) (lf 124809469231136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 8560009908611962896406) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3522881) (lf 936852087324147744) (lf 1597575)) (node (lf 270361) (lf 1026938371710943318) (lf 270361) (lf 270361)) (node (lf 5973286983) (lf 1026933971449659446) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 17181925566) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 3441003) (lf 1153030367398641702) (lf 1155085)) (node (lf 12416524453) (lf 963857187447685150) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758551566) (lf 9298140911126400680014) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906709681) (lf 140750105968652) (lf 15906709681) (lf 15906709681))) (node (node (lf 1243006692703223812) (lf 113258623778860) (lf 122060287737944) (lf 1243006692703223812)) (node (lf 3691405347) (lf 1026922976333217836) (lf 3691405347) (lf 3691405347)) (node (lf 12618104419557713788998) (lf 1022407285298987028) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140753998905528) (lf 140752387686414) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 12550627467) (lf 112159112134710) (lf 12550627467) (lf 12550627467)) (node (lf 12685107381) (lf 9371909855430677545006) (lf 12685107381) (lf 12685107381)) (node (lf 1004422578034032798) (lf 124809469263908) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293455) (lf 103364160094230) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3457359) (lf 1153035864554209312) (lf 1105927)) (node (lf 55528357437477) (lf 1144034160575987719) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638077641) (lf 1135033558256894006) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 1022435876628267088) (lf 1958115) (lf 1958115))) (node (node (lf 81605370723245044522893318) (lf 3441021) (lf 1044939578966605872) (lf 81605370723245044522893318)) (node (lf 12550758539) (lf 8043699237328807100446) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 9371972930014716657754) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958547) (lf 6124994650483552600078) (lf 958547) (lf 958547))) (node (node (lf 30238650327059) (lf 139646432804869) (lf 140751448555600) (lf 30238650327059)) (node (lf 11363716797751741415444) (lf 981902372551442476) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 135804653068439) (lf 1022418280549646358) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711436586065756252) (lf 1153018271562596372) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10805747853) (lf 918836587491065914) (lf 10805747853) (lf 10805747853)) (node (lf 21475295264) (lf 7527109350565335220276) (lf 21475295264) (lf 21475295264)) (node (lf 1892579) (lf 138003608813606) (lf 1892579) (lf 1892579)) (node (lf 3277083) (lf 936831192039817238) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760605869320014184452) (lf 3342681) (lf 122058408493092) (lf 79791760605869320014184452)) (node (lf 56628540153895) (lf 1144040758250029158) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504387) (lf 8412679170193105797178) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 127558583386204) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 86870478651422) (lf 936853188446388280) (lf 5435957263)) (node (lf 97318524510375) (lf 9298185920734395400222) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448465) (lf 138001326899212) (lf 14027448465) (lf 14027448465)) (node (lf 1859795) (lf 7674566188674247294990) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 981880385204600878) (lf 936857580318883910) (lf 2214797335)) (node (lf 11437512781245968695334) (lf 7527082325669036064814) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1777865) (lf 124804905271322) (lf 1777865) (lf 1777865)) (node (lf 9445881521099734106302) (lf 140747421220884) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1288047087694594062) (lf 1135009369739460666) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 13490495683) (lf 8486430114392524308532) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 140754334122032) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 1153009475872096282) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 999889287967440928) (lf 548875)) (node (lf 122608365592727) (lf 963883579015348302) (lf 122608365592727) (lf 122608365592727)) (node (lf 118211393151171) (lf 1035930175722176566) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257893) (lf 16846143676) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812062219) (lf 3408231) (lf 972880884745830438) (lf 1812062219)) (node (lf 7046766631) (lf 6862999530218191224862) (lf 7046766631) (lf 7046766631)) (node (lf 130305886822541) (lf 9298122895628379537484) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 1153003977374351372) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 1144001175697211422) (lf 17181425852) (lf 1812127763)) (node (lf 1450033) (lf 102258474139692) (lf 1450033) (lf 1450033)) (node (lf 14564352149) (lf 1022425976594284558) (lf 14564352149) (lf 14564352149)) (node (lf 17249001705) (lf 140750240202766) (lf 17249001705) (lf 17249001705))) (node (node (lf 32437673615371) (lf 1026919680147488820) (lf 32437673615371) (lf 32437673615371)) (node (lf 105016045559979) (lf 9297996778346138517550) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369933) (lf 140754333990944) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 999889287296352278) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3227973) (lf 140750106132512) (lf 1335443)) (node (lf 88521290481808) (lf 1135024762768031830) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028805) (lf 981902372551442486) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 124807723843652) (lf 909411) (lf 909411))) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 999917875672842278) (lf 9887797121270329483268)) (node (lf 15637881001) (lf 1134993975837900830) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300559) (lf 9372081009808703979598) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248886993) (lf 140750240186380) (lf 17248886993) (lf 17248886993))) (node (node (lf 10268876947) (lf 119852807585797) (lf 127555966140508) (lf 10268876947)) (node (lf 12148170899) (lf 927853678659469356) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 124807187431444) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024123) (lf 855768601528057876) (lf 1024123) (lf 1024123))) (node (node (lf 120407194820755) (lf 117656670355510) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911243935) (lf 9371927869829187059758) (lf 105015911243935) (lf 105015911243935)) (node (lf 6241853521) (lf 1022413883576811558) (lf 6241853521) (lf 6241853521)) (node (lf 3277077) (lf 936853186164686870) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3244369) (lf 140748226527264) (lf 581639)) (node (lf 88255274414891845003001860) (lf 1035953267681312868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107537483) (lf 7896125300132025040954) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 1044959922079203408) (lf 1859787) (lf 1859787))) (node (node (lf 113810124955787) (lf 3359103) (lf 1153030368069730352) (lf 113810124955787)) (node (lf 59926403915789) (lf 7896134291938117009438) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125265038) (lf 9371981942711529554020) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974899) (lf 7674521152677973508110) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 810743599364210734) (lf 14899724380) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 1144031961552699436) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 1022435872735952918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606910140) (lf 972880883537870868) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 846764701211852940) (lf 963872580610506757) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 97322144410151951708749891) (lf 8486340042399976734772) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 59930430971941) (lf 1022418282294476848) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522847) (lf 122055857766422) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1384583) (lf 3473755) (lf 140750240383012) (lf 1384583)) (node (lf 88858040197222780681601030) (lf 86865042833438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 8412697184591615311930) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 138004280361064) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288604689) (lf 86870344515614) (lf 999907981276004408) (lf 3288604689)) (node (lf 97318524477583) (lf 810743593928343596) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 1022431474018287628) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 1153009475066789902) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 1035923578652311557) (lf 1153040265150922822) (lf 3825410069)) (node (lf 1515577) (lf 9297969756748374245422) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374874) (lf 1022407286104293408) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105599) (lf 7305604289999667413014) (lf 2105599) (lf 2105599))) (node (node (lf 105014166282395) (lf 1144016568994218042) (lf 105014166282395) (lf 105014166282395)) (node (lf 15369576645) (lf 9298122882434240004148) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777095) (lf 1022424879901212728) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440943) (lf 999895884634652698) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 999890387479085088) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 1035941170838618117) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7896134315035445444742) (lf 963882476215304246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 124807724646468) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476770955) (lf 3539303) (lf 882809991709884454) (lf 11476770955)) (node (lf 3825606697) (lf 8043591150937750011934) (lf 3825606697) (lf 3825606697)) (node (lf 1062963875027697804) (lf 9371927886321861476428) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17248936169) (lf 999889286625263628) (lf 17248936169) (lf 17248936169))) (node (node (lf 14161191059) (lf 98964972404780) (lf 108864268369990) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 119852807667756) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14497235092) (lf 124809469083662) (lf 14497235092) (lf 14497235092)) (node (lf 16577798329) (lf 1153030365788028942) (lf 16577798329) (lf 16577798329))) (node (node (lf 10404224882845061103626) (lf 1135006071070359604) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911276699) (lf 8412634127599762243630) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612367) (lf 124807187562532) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244301) (lf 999890386807996438) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106501) (lf 3162439) (lf 122058542678048) (lf 106501)) (node (lf 11476967587) (lf 1026940570734198874) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 1144031961552699446) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 1022431477910601798) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 3539315) (lf 999900284157624368) (lf 1171471)) (node (lf 3959791659) (lf 7896044219945569435678) (lf 3959791659) (lf 3959791659)) (node (lf 131405666967695) (lf 9371927891819419615318) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153052362330144976) (lf 999913475881435148) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 12147957909) (lf 125353251864620) (lf 140753059151976) (lf 12147957909)) (node (lf 1482805) (lf 1035940071326973996) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 124804502618132) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072827) (lf 1153009475469443092) (lf 2072827) (lf 2072827))) (node (node (lf 120409073868947) (lf 125353251864630) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844126878) (lf 9372080992216517935150) (lf 105015844126878) (lf 105015844126878)) (node (lf 193520221225040) (lf 138001461329958) (lf 193520221225040) (lf 193520221225040)) (node (lf 3211543) (lf 140750240268310) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3424599) (lf 7305658340891777351716) (lf 1630343)) (node (lf 125906229469349) (lf 1144039658604183652) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107521035) (lf 9298077849736501100602) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 124809469689944) (lf 1663147) (lf 1663147))) (node (node (lf 7600770206283894702214) (lf 3473791) (lf 140749300269104) (lf 7600770206283894702214)) (node (lf 11068532857727317475340) (lf 9298086841542593069086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465225) (lf 1022398488668962828) (lf 5436465225) (lf 5436465225)) (node (lf 111830139851395718072385586) (lf 7231817309306648477710) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118208171532435) (lf 837765197128482862) (lf 17181687998) (lf 118208171532435)) (node (lf 103915996881045) (lf 1144034160575987756) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1044959918186889238) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141422) (lf 122058542579732) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 103364428988556) (lf 981886982408585274) (lf 103364428988556) (lf 103364428988556)) (node (lf 14161600707) (lf 7896125296833490157620) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 1022431476434206768) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 6125039693076896153626) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3375457) (lf 1044925280483508260) (lf 1384581)) (node (lf 127004935774371) (lf 963857187447603230) (lf 127004935774371) (lf 127004935774371)) (node (lf 51132727140365) (lf 8486529196882861523002) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735143) (lf 140753059471464) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 918821194328277022) (lf 1153035866164822072) (lf 10805715087)) (node (lf 105015105904807) (lf 927837185984806956) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107586627) (lf 1044959917515800588) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 999890386271125518) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 1135002772669693998) (lf 999917878491414608) (lf 5973155865)) (node (lf 3825639449) (lf 927837185984872494) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 124807187529760) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 6051252714582900473878) (lf 3227907) (lf 3227907))) (node (node (lf 122606352326807) (lf 981896878013235276) (lf 122606352326807) (lf 122606352326807)) (node (lf 47834058006599) (lf 9298140896832749518900) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394310) (lf 124809469427768) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 122058408411162) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 140750240301082) (lf 548869)) (node (lf 105014032031895) (lf 1035940073541779532) (lf 105014032031895) (lf 105014032031895)) (node (lf 56630687948871) (lf 9371981916323250487348) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 124807724630084) (lf 1908841) (lf 1908841))) (node (node (lf 1384601) (lf 3539297) (lf 1153018272770555942) (lf 1384601)) (node (lf 1035920284480454790) (lf 1144001175226777630) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939107644646129676) (lf 9372080998813587701818) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449731119) (lf 1152999579327774732) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 981871589111578654) (lf 107764891746372) (lf 14026940557)) (node (lf 131404458745999) (lf 98959670804524) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728659) (lf 1022405085873045518) (lf 1728659) (lf 1728659)) (node (lf 7986667575) (lf 1153022669206519822) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780629) (lf 837768495797583924) (lf 122060286951512) (lf 10805780629)) (node (lf 1531963) (lf 1144009971319881774) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868826) (lf 1022431475360464928) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3514795) (lf 7674566193072293806102) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138823) (lf 3408193) (lf 828750298540867616) (lf 1138823)) (node (lf 2214846489) (lf 1144027564110495822) (lf 2214846489) (lf 2214846489)) (node (lf 1646665) (lf 1144026463994478646) (lf 1646665) (lf 1646665)) (node (lf 1908937) (lf 16846143678) (lf 1908937) (lf 1908937))) (node (node (lf 11476885643) (lf 3309929) (lf 7305793449980110340134) (lf 11476885643)) (node (lf 12416524455) (lf 837756396002263070) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 9372081008709192351820) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040730801) (lf 104466222252044) (lf 16040730801) (lf 16040730801))) (node (node (lf 14161240211) (lf 112159112134700) (lf 122059750867024) (lf 14161240211)) (node (lf 3691421747) (lf 918836583665713196) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 140754333843470) (lf 48934106488855) (lf 48934106488855)) (node (lf 15638143161) (lf 1153040261392826382) (lf 15638143161) (lf 15638143161))) (node (node (lf 14698143899) (lf 1144013270459334708) (lf 14698143899) (lf 14698143899)) (node (lf 9224227824150619963546) (lf 9371873826633658515502) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699579551) (lf 1022431475628900388) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211535) (lf 1153018271696814102) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1220741) (lf 3457357) (lf 1153030366995988512) (lf 1220741)) (node (lf 8338730055520019054755) (lf 1135026961791287386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 1035953265466703926) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 1044959921408114758) (lf 2056429) (lf 2056429))) (node (node (lf 81605370651179753903570950) (lf 3375485) (lf 140750106263600) (lf 81605370651179753903570950)) (node (lf 12550791339) (lf 9371783745845017919518) (lf 12550791339) (lf 12550791339)) (node (lf 122609439662223) (lf 9372081014206750490710) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153051262549885104) (lf 140752387670028) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 30238650343447) (lf 138546786959365) (lf 972891881472720976) (lf 30238650343447)) (node (lf 11363716797751741530148) (lf 1026933971449659436) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 118211661586583) (lf 1022405086409916438) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 1153012774004375572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403094669) (lf 138547525812278) (lf 10403094669) (lf 10403094669)) (node (lf 3825606689) (lf 1026919677798301748) (lf 3825606689) (lf 3825606689)) (node (lf 843875) (lf 1022435873809694758) (lf 843875) (lf 843875)) (node (lf 3162395) (lf 891795195766030358) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598033) (lf 3227993) (lf 828752497564123172) (lf 598033)) (node (lf 1026919682362613892) (lf 1135033558995271782) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893198019) (lf 9298086856935755857978) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 140754334449752) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 126452897726469) (lf 122058408656952) (lf 1140973581)) (node (lf 25841409253391) (lf 9298140884738121613342) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448525) (lf 1022408384273760268) (lf 14027448525) (lf 14027448525)) (node (lf 2056419) (lf 855771899660337166) (lf 2056419) (lf 2056419))) (node (node (lf 963857191810515078) (lf 927837189810274350) (lf 1153040265016705092) (lf 963857191810515078)) (node (lf 846777897163456660) (lf 1144040757645852716) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1777879) (lf 1022424877887946778) (lf 1777879) (lf 1777879)) (node (lf 141304358756543) (lf 1153035863748902932) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 18144022421519) (lf 1035930175722176519) (lf 18144022421519) (lf 18144022421519)) (node (lf 97926681079912863791333380) (lf 9371864822732938641460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1044961022799544484) (lf 140749300326448) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3326247) (lf 720660608948895770) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3473719) (lf 140747823874074) (lf 548871)) (node (lf 122608365592731) (lf 1144026464464650316) (lf 122608365592731) (lf 122608365592731)) (node (lf 98531217821735768226848774) (lf 963872580610506806) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621353597059530792) (lf 15235252316) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1138699) (lf 3457381) (lf 8560118003799113007142) (lf 1138699)) (node (lf 2751782949) (lf 8043564129339985739806) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 9371873843126332932172) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958063) (lf 1153002877862707212) (lf 1958063) (lf 1958063))) (node (node (lf 1204243) (lf 1035914784774340638) (lf 12752224348) (lf 1204243)) (node (lf 8781505959783715651726) (lf 1026919677798285356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 1022418280012775438) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 140750105985038) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942553) (lf 963869285364187188) (lf 17181687900) (lf 14563942553)) (node (lf 1414197357163397146) (lf 8043618181331607306286) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 6241869901) (lf 138003608764448) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 1153009475603660822) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3547567) (lf 972880884343177248) (lf 1204363)) (node (lf 270353) (lf 1026938371845161046) (lf 270353) (lf 270353)) (node (lf 7047028807) (lf 1035941170838618166) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 1022425980218163268) (lf 1007725) (lf 1007725))) (node (node (lf 9887652990688889487364) (lf 3457387) (lf 936839988132839462) (lf 9887652990688889487364)) (node (lf 15637749925) (lf 981871586225602590) (lf 15637749925) (lf 15637749925)) (node (lf 12322920480632667160590) (lf 9298185947122674466894) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17248919761) (lf 891817189219811340) (lf 17248919761) (lf 17248919761))) (node (node (lf 10182836929063844724740) (lf 113258757996588) (lf 1044953873423073368) (lf 10182836929063844724740)) (node (lf 3691405331) (lf 1035930175722176556) (lf 3691405331) (lf 3691405331)) (node (lf 12618104419557713788950) (lf 1022408384810631188) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 135255501242552) (lf 1153049057485979662) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14698111115) (lf 112159246352438) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 8412697177994545545262) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530088606) (lf 1044959919126413348) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178773) (lf 122058408378390) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3490127) (lf 999917875270189088) (lf 122887)) (node (lf 55528894341157) (lf 1144034161180262490) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 1144040757645852726) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 124808529150032) (lf 2056431) (lf 2056431))) (node (node (lf 113810124972175) (lf 3473789) (lf 140750240481328) (lf 113810124972175)) (node (lf 837765199679471754) (lf 8412634118803669221406) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8191291231262545068174) (lf 9298194960918998990938) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958515) (lf 855766402102116366) (lf 958515) (lf 958515))) (node (node (lf 47832447049751) (lf 139646903238700) (lf 118760007237720) (lf 47832447049751)) (node (lf 103916265447603) (lf 1026938369496236076) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116066455) (lf 1022424877619511318) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065690716) (lf 1153022669609173012) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12684894357) (lf 918836587625283642) (lf 12684894357) (lf 12684894357)) (node (lf 21475229728) (lf 7600896326860307644468) (lf 21475229728) (lf 21475229728)) (node (lf 1859779) (lf 1044959919260631078) (lf 1859779) (lf 1859779)) (node (lf 3359007) (lf 999913476552523798) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1106053) (lf 3359067) (lf 140750106165284) (lf 1106053)) (node (lf 30239724199971) (lf 1144052852743716988) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698504331) (lf 8486466146488078221370) (lf 14698504331) (lf 14698504331)) (node (lf 1941733) (lf 17181728860) (lf 1941733) (lf 1941733))) (node (node (lf 2214731789) (lf 783713205641134110) (lf 104465953423416) (lf 2214731789)) (node (lf 105015240155307) (lf 9371972897029367824414) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 124807321583628) (lf 14027432137) (lf 14027432137)) (node (lf 1859763) (lf 720654011879129102) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 981880385338818606) (lf 999913479773749318) (lf 3825410071)) (node (lf 11437512781245968695318) (lf 8043591159733843034158) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1777817) (lf 124809469181978) (lf 1777817) (lf 1777817)) (node (lf 9408965512754617893054) (lf 140752387735572) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1288047087694561294) (lf 1144016568389681157) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 13758931139) (lf 9298086853637220974644) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 124807187726392) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 999890387076431898) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 1153011675298037792) (lf 286739)) (node (lf 122608365592719) (lf 981897977524863054) (lf 122608365592719) (lf 122608365592719)) (node (lf 127007486173379) (lf 1135009369000722486) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908967) (lf 127558584074344) (lf 1908967) (lf 1908967))) (node (node (lf 2885902347) (lf 3424615) (lf 103365233836070) (lf 2885902347)) (node (lf 3288670245) (lf 7527082316872943042590) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027697860) (lf 9371909871923351961676) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718415) (lf 1153009474932572172) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 1144001175831429150) (lf 122058945560644) (lf 10134659219)) (node (lf 3288719405) (lf 112155286749228) (lf 3288719405) (lf 3288719405)) (node (lf 14161584277) (lf 1022431474152505358) (lf 14161584277) (lf 14161584277)) (node (lf 17249001689) (lf 882783598464761870) (lf 17249001689) (lf 17249001689))) (node (node (lf 50031738740763) (lf 1035926877187244037) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559963) (lf 9371783754641110941742) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099727) (lf 1022408385884373028) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326217) (lf 1153011674626949142) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3260741) (lf 936853186835775520) (lf 1597587)) (node (lf 1335331) (lf 1135024762902249558) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 1026938369496236086) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 124809469526084) (lf 909387) (lf 909387))) (node (node (lf 13758472331) (lf 3391859) (lf 122056931508262) (lf 13758472331)) (node (lf 8560118009301034123428) (lf 1144001175226859550) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609573945543) (lf 8412697199984778100822) (lf 122609573945543) (lf 122609573945543)) (node (lf 17248886961) (lf 999906878811570188) (lf 17248886961) (lf 17248886961))) (node (node (lf 12147925139) (lf 119855693643820) (lf 17181409372) (lf 12147925139)) (node (lf 12550824099) (lf 963882476215304236) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1022424877485293588) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040507) (lf 999883789603913748) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776331) (lf 117656804573238) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866543) (lf 9298185929530488422446) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241853473) (lf 1022418281623388198) (lf 6241853473) (lf 6241853473)) (node (lf 3293461) (lf 104463671722006) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3260753) (lf 140752387833888) (lf 1171591)) (node (lf 99517145063587) (lf 1135032459349426276) (lf 99517145063587) (lf 99517145063587)) (node (lf 5302214723) (lf 8043699252721969889338) (lf 5302214723) (lf 5302214723)) (node (lf 1859755) (lf 140752723771472) (lf 1859755) (lf 1859755))) (node (node (lf 113811198697611) (lf 3383707) (lf 1153035865627951152) (lf 113811198697611)) (node (lf 11068262641749675245580) (lf 8043708244528061857822) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8781650092016033906830) (lf 9372081021903331885156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811091) (lf 999881590177972238) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279848181766) (lf 810743599498428462) (lf 127556100358236) (lf 84023517546408279848181766)) (node (lf 103916265447589) (lf 1026940568519524396) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 124804636835862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140754468946108) (lf 122058408362004) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 87971266199692) (lf 963872580610506759) (lf 87971266199692) (lf 87971266199692)) (node (lf 13356277955) (lf 9297996781644673400884) (lf 13356277955) (lf 13356277955)) (node (lf 64328477483045) (lf 124807187660848) (lf 64328477483045) (lf 64328477483045)) (node (lf 3227941) (lf 140747555438614) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646727) (lf 3490139) (lf 999913477492047908) (lf 1646727)) (node (lf 88859811084653856798556166) (lf 837756396002181150) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 8486484160886587736122) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676941) (lf 17181687907) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 86870478733342) (lf 1153030368606601272) (lf 5436088337)) (node (lf 105015240155279) (lf 95661135872044) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 1022435872064864268) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 999889286759481358) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 1035923580733145134) (lf 122059078991942) (lf 5972893717)) (node (lf 3825655861) (lf 9371756733043346669614) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388745191309338) (lf 1022408385615937568) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105597) (lf 7674539171474529533974) (lf 2105597) (lf 2105597))) (node (node (lf 122606352326811) (lf 927853682484691020) (lf 122606352326811) (lf 122606352326811)) (node (lf 15369609413) (lf 9371909858729212428340) (lf 15369609413) (lf 15369609413)) (node (lf 128108608413863) (lf 1022431476971077688) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 1153018271965249562) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1153012774809681952) (lf 1138821)) (node (lf 8191210140627843104910) (lf 1035941173053407310) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486430125394151096454) (lf 981896874993221686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 124807858864198) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 3178857) (lf 936853187238428710) (lf 13624254603)) (node (lf 7046832169) (lf 8412526032412612132894) (lf 7046832169) (lf 7046832169)) (node (lf 1062962225558880396) (lf 9298185946023162839116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040927441) (lf 999890386136907788) (lf 16040927441) (lf 16040927441))) (node (node (lf 10403111059) (lf 8925921324) (lf 122059079778374) (lf 10403111059)) (node (lf 11879702697) (lf 125351036895276) (lf 11879702697) (lf 11879702697)) (node (lf 118761350267028) (lf 1044959917650018318) (lf 118761350267028) (lf 118761350267028)) (node (lf 16577667257) (lf 936826793993306126) (lf 16577667257) (lf 16577667257))) (node (node (lf 10404368998033136959498) (lf 1135006071204577332) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015911211163) (lf 9298077843139431333934) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245034143) (lf 138001327095844) (lf 122610245034143) (lf 122610245034143)) (node (lf 3260685) (lf 1153012774138593302) (lf 3260685) (lf 3260685)))) (node (node (node (lf 172037) (lf 3211591) (lf 140750240350240) (lf 172037)) (node (lf 12013838499) (lf 1026940570868416602) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 1026940568519524406) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 1022435875957178438) (lf 614443) (lf 614443))) (node (node (lf 43432789811215) (lf 3252619) (lf 1153022671488221232) (lf 43432789811215)) (node (lf 3959808043) (lf 8043618172535514284062) (lf 3959808043) (lf 3959808043)) (node (lf 122609439695047) (lf 9298185951520720978006) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153052362330144944) (lf 1153035863212032012) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1253525) (lf 125351036813319) (lf 140750643249220) (lf 1253525)) (node (lf 31339638579237) (lf 1135019264605519916) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 124809469132820) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 855774099086278676) (lf 2089211) (lf 2089211))) (node (node (lf 8043618172539877081226) (lf 126450682740741) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139650796044462) (lf 918833285130797108) (lf 139650796044462) (lf 139650796044462)) (node (lf 193520221224992) (lf 1022424878693253158) (lf 193520221224992) (lf 193520221224992)) (node (lf 3227927) (lf 882787996511272982) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3473751) (lf 999890387747520548) (lf 139271)) (node (lf 810740302977712260) (lf 1144039658134208519) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893214411) (lf 9371864826031473524794) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 138003609223256) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 140752387964976) (lf 7600842263877932630150)) (node (lf 11068532859376786243596) (lf 9371873817837565493278) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465169) (lf 1022399588180606988) (lf 5436465169) (lf 5436465169)) (node (lf 2056439) (lf 7305604285601620901902) (lf 2056439) (lf 2056439))) (node (node (lf 711652314142883974) (lf 837765197262700590) (lf 140753059168360) (lf 711652314142883974)) (node (lf 846777897163571364) (lf 1035953265466703916) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5973401673) (lf 140752723296278) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884832141422) (lf 1044939577087557652) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 103364831641740) (lf 1026922978548154426) (lf 103364831641740) (lf 103364831641740)) (node (lf 8338874188302428700867) (lf 8043699249423435006004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1022435874480783408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 855771900465643546) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646725) (lf 3408225) (lf 140748494962724) (lf 1646725)) (node (lf 127005338443943) (lf 981871586225520670) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132458639373) (lf 9298185936127558189114) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 140754334580840) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 918821194462494750) (lf 122058139467832) (lf 11879456911)) (node (lf 96218744414351) (lf 981880382318559276) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107586579) (lf 140752723214348) (lf 6107586579) (lf 6107586579)) (node (lf 8523800663) (lf 1153012773601722382) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 1144009971790233646) (lf 1153040265822011472) (lf 10268893333)) (node (lf 11511025036863824265240) (lf 963865983540707374) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245066907) (lf 124807321747488) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 6125039690877872898070) (lf 3260675) (lf 3260675))) (node (node (lf 105014166282383) (lf 1026932874152804428) (lf 105014166282383) (lf 105014166282383)) (node (lf 56630151028807) (lf 9371927873127721943092) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394278) (lf 138003608961080) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326257) (lf 140750106083354) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 1153035864151556122) (lf 90119)) (node (lf 122606218076311) (lf 1135019265209892940) (lf 122606218076311) (lf 122606218076311)) (node (lf 98530627489893313900199942) (lf 9372080995515052818484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 138001864163396) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1646745) (lf 3375461) (lf 855785095410679846) (lf 1646745)) (node (lf 1035923583082487942) (lf 6862972508620426952734) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724082885) (lf 7896134317226884448332) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958119) (lf 6051198665889813790732) (lf 1958119) (lf 1958119))) (node (node (lf 11879587985) (lf 981871589245796382) (lf 108864403374150) (lf 11879587985)) (node (lf 7010555477762724118670) (lf 918833285130780716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 1022407284896333838) (lf 14698602707) (lf 14698602707)) (node (lf 2089207) (lf 104466222268430) (lf 2089207) (lf 2089207))) (node (node (lf 12416393365) (lf 918833288956182580) (lf 140751984623704) (lf 12416393365)) (node (lf 32439015923739) (lf 7527109347266800336942) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331803290) (lf 1022435873407041568) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3547567) (lf 720658409925640214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3440961) (lf 1153022670414479392) (lf 1204359)) (node (lf 2214846481) (lf 981902375437156438) (lf 2214846481) (lf 2214846481)) (node (lf 4899528773) (lf 963883575726948406) (lf 4899528773) (lf 4899528773)) (node (lf 1908905) (lf 127558584090728) (lf 1908905) (lf 1908905))) (node (node (lf 13624369291) (lf 3359083) (lf 1153029267886997542) (lf 13624369291)) (node (lf 15637749927) (lf 918821190502891550) (lf 15637749927) (lf 15637749927)) (node (lf 61028197523471) (lf 9371909873022863589454) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248919785) (lf 103363489005580) (lf 17248919785) (lf 17248919785))) (node (node (lf 7748434236364146507923) (lf 112155286667271) (lf 140751448539216) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 963872580610506796) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 1022399588717477908) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753999036632) (lf 122055320895502) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12550627475) (lf 102263507337270) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 8043744282121173909550) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699514015) (lf 1022435873675477028) (lf 140202699514015) (lf 140202699514015)) (node (lf 3244303) (lf 1153022669743390742) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1351813) (lf 3408207) (lf 936836689597956128) (lf 1351813)) (node (lf 1351717) (lf 1135026961925505114) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 1135032458745249846) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 140752723689542) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 891817191635730480) (lf 81605370723237347941498886)) (node (lf 11745452171) (lf 7600977379558972555294) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 8486529214475047567450) (lf 131405532684431) (lf 131405532684431)) (node (lf 974965) (lf 999880490666328078) (lf 974965) (lf 974965))) (node (node (lf 47830836387863) (lf 138547391594540) (lf 114361960726608) (lf 47830836387863)) (node (lf 11363716797751741530132) (lf 1135020364117164076) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804653068487) (lf 1022407285433204758) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020088513050675347548) (lf 855780696156143636) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684845205) (lf 139646903238710) (lf 12684845205) (lf 12684845205)) (node (lf 175925618933792) (lf 1135006070465806388) (lf 175925618933792) (lf 175925618933792)) (node (lf 811075) (lf 124805710577702) (lf 811075) (lf 811075)) (node (lf 3195163) (lf 999907978994302998) (lf 3195163) (lf 3195163)))) (node (node (node (lf 598041) (lf 3277145) (lf 1153022670682914852) (lf 598041)) (node (lf 1368103) (lf 1144040757645852677) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 9371873833230728282170) (lf 14698537163) (lf 14698537163)) (node (lf 8389501005) (lf 15235530844) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731791) (lf 138547525812229) (lf 1044938479991849016) (lf 2214731791)) (node (lf 11142328842871013457958) (lf 9371927861033094037534) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 114912858316945) (lf 1022413881831981068) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056403) (lf 7231844330904412749838) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 963865986695086126) (lf 122058944774212) (lf 1253401)) (node (lf 31339772796951) (lf 1144052852273938476) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384969) (lf 1022425977399590938) (lf 14564384969) (lf 14564384969)) (node (lf 140204310257855) (lf 1153040261795479572) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 17044242358287) (lf 1035930177937129530) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953940559313576148996) (lf 8043708256622689763380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062975421309026468) (lf 140752723509296) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375405) (lf 999887088541499418) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 140752387784730) (lf 155659)) (node (lf 105014031999119) (lf 1144026463994478599) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393167559) (lf 981886979388424246) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621353596925313064) (lf 16845865052) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1006739467) (lf 3506533) (lf 1153022670817132582) (lf 1006739467)) (node (lf 3288670247) (lf 9297942726354516951070) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 8043744298613848326220) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 855766401967898636) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 1134993976442454046) (lf 14899724476) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 1135006070465789996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 138001326915598) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 104463134851086) (lf 17114783959) (lf 17114783959))) (node (node (lf 14564139161) (lf 981883683873701940) (lf 140753058463836) (lf 14564139161)) (node (lf 11585104749883086422042) (lf 8412553062806469427246) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369947) (lf 1044959918857977888) (lf 8389369947) (lf 8389369947)) (node (lf 3227913) (lf 6789140491931134230550) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3424579) (lf 103364831182880) (lf 1335435)) (node (lf 10805829785) (lf 1035945570965700694) (lf 10805829785) (lf 10805829785)) (node (lf 5436416069) (lf 1135020364117164086) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 1022431477776384068) (lf 893003) (lf 893003))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 999913477626265638) (lf 9887797105876965343236)) (node (lf 12416589993) (lf 1026907583170396190) (lf 12416589993) (lf 12416589993)) (node (lf 114912858300615) (lf 9371972923417646891086) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248919729) (lf 122058542514188) (lf 17248919729) (lf 17248919729))) (node (node (lf 1243022085866012676) (lf 117656670355500) (lf 140751985410136) (lf 1243022085866012676)) (node (lf 12550840499) (lf 1135009369000722476) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713690646) (lf 1022413882368851988) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140753059381432) (lf 855766402504769556) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 14698373275) (lf 113258623778870) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 8486484154289517969454) (lf 16980091061) (lf 16980091061)) (node (lf 1144036915530023070) (lf 140752723410980) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195157) (lf 140750106050582) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3178833) (lf 1153040262600785952) (lf 188423)) (node (lf 88253503491431971867082756) (lf 1035953265466703877) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 1144052852273938486) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 124809469624400) (lf 1958091) (lf 1958091))) (node (node (lf 113811198713999) (lf 3506557) (lf 1153029268558086192) (lf 113811198713999)) (node (lf 26941055131661) (lf 9298077834343338311710) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781587041621250719886) (lf 9372081016405773746266) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 7231799294908138962958) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 139646432804871) (lf 122060287754328) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 1035945568885194796) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 1022425977131155478) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347548) (lf 104466222317588) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684894349) (lf 927843786745823290) (lf 12684894349) (lf 12684894349)) (node (lf 1597507) (lf 8043618184630142189620) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 140752723427366) (lf 1859747) (lf 1859747)) (node (lf 3408159) (lf 1153035863883120662) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1187975) (lf 3391835) (lf 891817190830424100) (lf 1187975)) (node (lf 56628540137507) (lf 1144052852877934716) (lf 56628540137507) (lf 56628540137507)) (node (lf 8043708269824413548682) (lf 9298122885732774887482) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2072813) (lf 17181925468) (lf 2072813) (lf 2072813))) (node (node (lf 3288473613) (lf 810734803271188510) (lf 122058542874680) (lf 3288473613)) (node (lf 97318524510351) (lf 9298194927933650157598) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 1022424876948422668) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 999887087736193038) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 1026916381478387758) (lf 1153035867104346182) (lf 5972893719)) (node (lf 93696104703966975552176150) (lf 8412526041208705155118) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1794139) (lf 1044959918455324698) (lf 1794139) (lf 1794139)) (node (lf 17249067261) (lf 855768601662275606) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521357615255) (lf 1144016568860000314) (lf 88521357615255) (lf 88521357615255)) (node (lf 15369543875) (lf 9371873829932193398836) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 138001327259704) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359023) (lf 1153012774407028762) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 855775199403229216) (lf 548883)) (node (lf 7010483411371519295630) (lf 1026933973664432206) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127008023044291) (lf 1144016568389681206) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257865) (lf 17181728956) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 3457383) (lf 122058408509478) (lf 9597722763)) (node (lf 3825541157) (lf 7600869293167915466782) (lf 3825541157) (lf 3825541157)) (node (lf 936861435992506508) (lf 8412697194487219961932) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718383) (lf 7674584201973245181964) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 95666437472300) (lf 140750643232836) (lf 10403094675)) (node (lf 3288703017) (lf 113254932594732) (lf 3288703017) (lf 3288703017)) (node (lf 14564237461) (lf 1022435872199081998) (lf 14564237461) (lf 14564237461)) (node (lf 17249001657) (lf 999906878945787918) (lf 17249001657) (lf 17249001657))) (node (node (lf 50031738707987) (lf 1035926879268028468) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399648939) (lf 7896125293534955274286) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202699612375) (lf 1022413883442593828) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178765) (lf 855775198732140566) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3293509) (lf 972881983854805024) (lf 1597603)) (node (lf 2617548835) (lf 1144031962022789206) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 1035945568885194806) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 140752723673156) (lf 909355) (lf 909355))) (node (node (lf 13758505101) (lf 3424627) (lf 140748629180454) (lf 13758505101)) (node (lf 1400875) (lf 7527109338470707314718) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 8486484176279750525014) (lf 114912858267791) (lf 114912858267791)) (node (lf 15638077617) (lf 1153029266142167052) (lf 15638077617) (lf 15638077617))) (node (node (lf 1220755) (lf 119852807585799) (lf 127558248530024) (lf 1220755)) (node (lf 12550824083) (lf 981896874993221676) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1022425976996937748) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007707) (lf 1153006176934510612) (lf 1007707) (lf 1007707))) (node (node (lf 120407194820747) (lf 119855693643830) (lf 120407194820747) (lf 120407194820747)) (node (lf 140200551866527) (lf 9371972905825460846638) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241787937) (lf 124807187578918) (lf 6241787937) (lf 6241787937)) (node (lf 3326229) (lf 122058542596118) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3342673) (lf 6789149506826970382372) (lf 1237127)) (node (lf 125905424130211) (lf 1135032459483644004) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107553867) (lf 8412634134196832010298) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 140754334384208) (lf 2056395) (lf 2056395))) (node (node (lf 113811198828687) (lf 3408255) (lf 1153040263674527792) (lf 113811198828687)) (node (lf 11068532859376786292772) (lf 8412643126002923978782) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 9372081023002843512934) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 1153003977508569102) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 95666437537838) (lf 17181425756) (lf 118207768879251)) (node (lf 103916265447573) (lf 1035947767908483116) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 124809469149206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105000063164) (lf 140750106034196) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 103364831690900) (lf 963872583899070522) (lf 103364831690900) (lf 103364831690900)) (node (lf 13624713411) (lf 9371783757939645825076) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 124807321878576) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260709) (lf 1044957169407819798) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3539291) (lf 1153035864822644772) (lf 1187973)) (node (lf 88859811120682653817520134) (lf 918821190502809630) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140421) (lf 9298140900131284402234) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484301) (lf 17181728990) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436219409) (lf 837756401035460638) (lf 936849883737489464) (lf 5436219409)) (node (lf 131404458762415) (lf 837765192095219756) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839151171) (lf 124803965747212) (lf 5839151171) (lf 5839151171)) (node (lf 7852564533) (lf 1153011674090078222) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825475609) (lf 1035923580867362862) (lf 140750776664134) (lf 3825475609)) (node (lf 3825655849) (lf 837765192095285294) (lf 3825655849) (lf 3825655849)) (node (lf 104576584816600607743361050) (lf 1022413883174158368) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162371) (lf 999883789738131478) (lf 3162371) (lf 3162371))) (node (node (lf 88521357582479) (lf 963882479369502796) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412634141899923931268) (lf 8412697181293080428596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 1022435875017654328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522863) (lf 104466222366746) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 792721501521838112) (lf 1204357)) (node (lf 8191210140627843072142) (lf 1135020364721520718) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486466154191170060422) (lf 1026932871938015286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908965) (lf 124808529952848) (lf 1908965) (lf 1908965))) (node (node (lf 10403045515) (lf 3211625) (lf 104464745463846) (lf 10403045515)) (node (lf 7046897705) (lf 8486313008707584557086) (lf 7046897705) (lf 7046897705)) (node (lf 1062963875027648652) (lf 9371972922318135263308) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040927409) (lf 1153018271025725452) (lf 16040927409) (lf 16040927409))) (node (node (lf 12013723795) (lf 9060139052) (lf 140750777450566) (lf 12013723795)) (node (lf 11879702673) (lf 126450682740780) (lf 11879702673) (lf 11879702673)) (node (lf 14094467220) (lf 140747018625038) (lf 14094467220) (lf 14094467220)) (node (lf 17248887001) (lf 999913476015652878) (lf 17248887001) (lf 17248887001))) (node (node (lf 10671579283) (lf 1144013269854748677) (lf 10671579283) (lf 10671579283)) (node (lf 102816351084699) (lf 9371864819434403758126) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612319) (lf 124807321780260) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293453) (lf 846773497035620374) (lf 3293453) (lf 3293453)))) (node (node (node (lf 303109) (lf 3227975) (lf 882793494069411872) (lf 303109)) (node (lf 11476983971) (lf 1035947767908483077) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 1035947767908483126) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 124807858061382) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 43432789794827) (lf 3449251) (lf 104466222546992) (lf 43432789794827)) (node (lf 3959775267) (lf 8412553054010376405022) (lf 3959775267) (lf 3959775267)) (node (lf 113813078204559) (lf 9371972927815693402198) (lf 113813078204559) (lf 113813078204559)) (node (lf 1071986469257216176) (lf 1153040261258608652) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12147957909) (lf 125353386082348) (lf 108864402587718) (lf 12147957909)) (node (lf 31339638464533) (lf 1144026463994478636) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1044959918052671508) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 1153011674492731412) (lf 2056411) (lf 2056411))) (node (node (lf 10805797013) (lf 126452763508790) (lf 10805797013) (lf 10805797013)) (node (lf 139650796044446) (lf 927840484519755828) (lf 139650796044446) (lf 139650796044446)) (node (lf 193520221159456) (lf 1022425978204897318) (lf 193520221159456) (lf 193520221159456)) (node (lf 3277079) (lf 999906879482658838) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3490135) (lf 1153012775078117412) (lf 204807)) (node (lf 1026913085091496068) (lf 1144039658738401380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758980291) (lf 7896134307331279798330) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 1044959922616074328) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581174406) (lf 3539327) (lf 1153049059767681072) (lf 7600842271574581174406)) (node (lf 1433647) (lf 8412679154799943008286) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1022401787203895308) (lf 5436448841) (lf 5436448841)) (node (lf 2023651) (lf 7674539167076483022862) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 918829990421299246) (lf 999907982081310788) (lf 7895918115861830975622)) (node (lf 846777897163571348) (lf 1135032458745249836) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 5973401625) (lf 140754333909014) (lf 5973401625) (lf 5973401625)) (node (lf 210015244730486) (lf 140750240251924) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 1302559) (lf 1026922978682372154) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8412634130898297126964) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 124806381666352) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227943) (lf 7231844337501482516506) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3440993) (lf 140752387866660) (lf 1253521)) (node (lf 127005338427555) (lf 1026907583170314270) (lf 127005338427555) (lf 127005338427555)) (node (lf 59929625468941) (lf 9371972912422530613306) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449927727) (lf 855762003921321996) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 927828393717252126) (lf 1044936275599786040) (lf 14026940559)) (node (lf 105015105904783) (lf 1026916379263352876) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761491) (lf 140754333827084) (lf 1761491) (lf 1761491)) (node (lf 8523800631) (lf 792711605917188110) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780631) (lf 1144009971924451374) (lf 122059750080592) (lf 10805780631)) (node (lf 12416622761) (lf 981880382318624814) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 138001461280800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 855771900197208086) (lf 3293443) (lf 3293443))) (node (node (lf 122606352326799) (lf 1026932871938015239) (lf 122606352326799) (lf 122606352326799)) (node (lf 56630687899719) (lf 9298185932829023305780) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 1044959920468590648) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 891817190159335450) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 1153040262198132762) (lf 155655)) (node (lf 105014032031887) (lf 1135019265344110668) (lf 105014032031887) (lf 105014032031887)) (node (lf 98531217785703672605851654) (lf 918836583665713206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 124807858847814) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1646761) (lf 3391845) (lf 7231952430489609371686) (lf 1646761)) (node (lf 1035923583015338118) (lf 7527055295275178770462) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 8043708269816829296716) (lf 114912724082829) (lf 114912724082829)) (node (lf 2089199) (lf 855765302456254476) (lf 2089199) (lf 2089199))) (node (node (lf 14027071633) (lf 1026907585385365534) (lf 114361961513040) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 963869282075574316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1022408384407977998) (lf 14430134467) (lf 14430134467)) (node (lf 2023655) (lf 103363623223310) (lf 2023655) (lf 2023655))) (node (node (lf 14563877013) (lf 918833289090400308) (lf 140752388292696) (lf 14563877013)) (node (lf 1414197357163462698) (lf 7600896323561772761134) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1126020317460381850) (lf 124805307924512) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3383707) (lf 999887088273063958) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3473729) (lf 104466222415904) (lf 1335431)) (node (lf 270367) (lf 981902375571374166) (lf 270367) (lf 270367)) (node (lf 5436416071) (lf 981897974504865846) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 17181728958) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 999907980068044838) (lf 7453250302387237781643)) (node (lf 11879653541) (lf 927828389891850270) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758551622) (lf 8412697195586731589710) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906709713) (lf 122058408296460) (lf 15906709713) (lf 15906709713))) (node (node (lf 1220629) (lf 112159246352428) (lf 118759873019992) (lf 1220629)) (node (lf 3959873587) (lf 981886979388424236) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 1022405086275698708) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999036600) (lf 140747018567694) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14698111123) (lf 102263641554998) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 9298122879135705120814) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144036915530088654) (lf 124805576359972) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260687) (lf 104466222333974) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1613957) (lf 3440975) (lf 999913477223612448) (lf 1613957)) (node (lf 29140078338083) (lf 1144034161046044762) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564335817) (lf 1144039658134208566) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 140754334302278) (lf 1941675) (lf 1941675))) (node (node (lf 81605370723245044590043142) (lf 3416479) (lf 122058542809136) (lf 81605370723245044590043142)) (node (lf 12550758563) (lf 7896125284738862252062) (lf 12550758563) (lf 12550758563)) (node (lf 131406606491791) (lf 9298185953719744233562) (lf 131406606491791) (lf 131406606491791)) (node (lf 958563) (lf 1153002877996924942) (lf 958563) (lf 958563))) (node (node (lf 47832447000599) (lf 138547525812268) (lf 122059750883408) (lf 47832447000599)) (node (lf 11363716796102272647188) (lf 1144027563506122796) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122609976533143) (lf 1022408384944848918) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436586065756268) (lf 999895884231999508) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684845197) (lf 139647037456438) (lf 12684845197) (lf 12684845197)) (node (lf 21475295280) (lf 1144013269854765108) (lf 21475295280) (lf 21475295280)) (node (lf 1876195) (lf 124809469280294) (lf 1876195) (lf 1876195)) (node (lf 3244315) (lf 1153030366324899862) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598057) (lf 3293529) (lf 104466222448676) (lf 598057)) (node (lf 30239724216359) (lf 1144040758115811430) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197963) (lf 8043744288718243676218) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 16846143580) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 86870344433694) (lf 140750106329144) (lf 3288473615)) (node (lf 11142328842871013457934) (lf 8486529181489698734110) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14027448521) (lf 1022418279878557708) (lf 14027448521) (lf 14027448521)) (node (lf 2056371) (lf 7305631307199385174030) (lf 2056371) (lf 2056371))) (node (node (lf 1677910037) (lf 963865986829303854) (lf 140750642446404) (lf 1677910037)) (node (lf 31339772698647) (lf 810743594062610478) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 1022431474957811738) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099734106334) (lf 122055723548692) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1288047087694594070) (lf 1135009369605242938) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 11953940561512800755716) (lf 8412643138097551884340) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 140749300523056) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 8560009910810986151962) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286731) (lf 3211577) (lf 855774099891585056) (lf 286731)) (node (lf 122606218043535) (lf 1144026464598868044) (lf 122606218043535) (lf 122606218043535)) (node (lf 127007486189767) (lf 1026922976333217846) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257893) (lf 15235530940) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812045835) (lf 3539301) (lf 104466222465062) (lf 1812045835)) (node (lf 3825541159) (lf 810734797969588254) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323533) (lf 8412679180088710447180) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 999881590043754508) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 1134993976576671774) (lf 127556101046376) (lf 1812111379)) (node (lf 8781505959233624260750) (lf 1144013269854748716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352197) (lf 1022424877082640398) (lf 14564352197) (lf 14564352197)) (node (lf 16577781975) (lf 122058542530574) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1026919680013271092) (lf 140753059430504) (lf 1269787)) (node (lf 105016045559987) (lf 8486340039101441851438) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605901) (lf 140752723378208) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260681) (lf 855774099220496406) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3195205) (lf 122058408460320) (lf 1597579)) (node (lf 10805829777) (lf 1035945571099918422) (lf 10805829777) (lf 10805829777)) (node (lf 5973286981) (lf 1144027563506122806) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1022435875822960708) (lf 892971) (lf 892971))) (node (node (lf 9887797121270128132100) (lf 3482023) (lf 1153035864956862502) (lf 9887797121270128132100)) (node (lf 15637815465) (lf 1035914782559354910) (lf 15637815465) (lf 15637815465)) (node (lf 122609573945547) (lf 9371981930616901648462) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906513073) (lf 1044939576550686732) (lf 15906513073) (lf 15906513073))) (node (node (lf 1243022086067363844) (lf 117656804573228) (lf 14899707996) (lf 1243022086067363844)) (node (lf 12148170915) (lf 1144016568389681196) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 1022418280415428628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056315) (lf 1153003977911222292) (lf 2056315) (lf 2056315))) (node (node (lf 102815008776339) (lf 113258757996598) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198964) (lf 9298140893534214635566) (lf 138551150198964) (lf 138551150198964)) (node (lf 1144036915261587614) (lf 140754334023716) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3227925) (lf 891817189890899990) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3211601) (lf 122056528855072) (lf 319495)) (node (lf 88255274378863047984037892) (lf 1035953267547095140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 7600977394952135344186) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 138003609157712) (lf 1958059) (lf 1958059))) (node (node (lf 96217938911371) (lf 3539325) (lf 999907980739133488) (lf 96217938911371)) (node (lf 26941055082509) (lf 9371864810638310735902) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 9298194966416557129828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974931) (lf 7305586271203111387150) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 139647037456428) (lf 140751985426520) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 1135024762163740716) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 1022431474689376278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754468946156) (lf 882808890990297108) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12684796045) (lf 927843786880041018) (lf 12684796045) (lf 12684796045)) (node (lf 4765294659) (lf 8412553066105004310580) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 140754334040102) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 1153040261929697302) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1253511) (lf 3440987) (lf 122058542710820) (lf 1253511)) (node (lf 56628540203047) (lf 810734797835304990) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 9371909862027747311674) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 127558584352872) (lf 1941709) (lf 1941709))) (node (node (lf 5435957261) (lf 810734803405406238) (lf 140750240546872) (lf 5435957261)) (node (lf 105015240155303) (lf 9372080983420424912926) (lf 105015240155303) (lf 105015240155303)) (node (lf 941365585509941392) (lf 1022425976460066828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1126035161941164210) (lf 8560009904213916385294) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214797333) (lf 1026916381612605486) (lf 999917877820325958) (lf 2214797333)) (node (lf 11437512780695877238806) (lf 8486313017503677579310) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388745191374922) (lf 140752723329050) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17249067261) (lf 7231817313704694988822) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521357615247) (lf 1144016568389681159) (lf 88521357615247) (lf 88521357615247)) (node (lf 13758963909) (lf 8043744285419708792884) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 124807321944120) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408175) (lf 846773497304055834) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 747685505248051232) (lf 548899)) (node (lf 8191075032088930599054) (lf 1026933973798649934) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127008023109831) (lf 927853678659469366) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257833) (lf 17181925564) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 3506535) (lf 140750106181670) (lf 10403029131)) (node (lf 7046766629) (lf 7896017198347805163550) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 9298140910026889052236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040714415) (lf 738667310877016076) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 95666571690028) (lf 972886383780364358) (lf 12013707411)) (node (lf 3288702993) (lf 117653515976748) (lf 3288702993) (lf 3288702993)) (node (lf 14497235140) (lf 124804099964942) (lf 14497235140) (lf 14497235140)) (node (lf 16577798361) (lf 1153029266276384782) (lf 16577798361) (lf 16577798361))) (node (node (lf 50031738707979) (lf 1035926879402246196) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911276715) (lf 8043699246124900122670) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099679) (lf 1022418281489170468) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195149) (lf 7305658333195195957270) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 104464342810656) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1144031962157006934) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 1135024762163740726) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 140754334285892) (lf 811083) (lf 811083))) (node (node (lf 918813498284261508) (lf 3506547) (lf 140752387883046) (lf 918813498284261508)) (node (lf 3154485291) (lf 7600896314765679738910) (lf 3154485291) (lf 3154485291)) (node (lf 122609573945487) (lf 9298140915524447191126) (lf 122609573945487) (lf 122609573945487)) (node (lf 17248690353) (lf 999907978323214348) (lf 17248690353) (lf 17248690353))) (node (node (lf 12147925139) (lf 119855827861548) (lf 17181687996) (lf 12147925139)) (node (lf 837768498751226002) (lf 1026932871938015276) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653084887) (lf 1022431474555158548) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007675) (lf 846764700808249364) (lf 1007675) (lf 1007675))) (node (node (lf 120409073901723) (lf 119855827861558) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551768223) (lf 9298194936729743179822) (lf 140200551768223) (lf 140200551768223)) (node (lf 5973352481) (lf 124807321796646) (lf 5973352481) (lf 5973352481)) (node (lf 3162391) (lf 1044939577221775382) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3408215) (lf 855775199671664676) (lf 1368199)) (node (lf 125906229436579) (lf 1144039658134208517) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521091) (lf 8486421110491804434490) (lf 6107521091) (lf 6107521091)) (node (lf 2056363) (lf 124809066020952) (lf 2056363) (lf 2056363))) (node (node (lf 6420178585566483398790) (lf 3441023) (lf 122057602596912) (lf 6420178585566483398790)) (node (lf 11068532859376786292748) (lf 8486430102297896402974) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465229) (lf 1022395190134030348) (lf 5436465229) (lf 5436465229)) (node (lf 679987) (lf 855768601125404686) (lf 679987) (lf 679987))) (node (node (lf 118208171548823) (lf 95666571755566) (lf 127558248546408) (lf 118208171548823)) (node (lf 101716973625493) (lf 1135026961187029036) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 138003608682518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 891817189756682260) (lf 2089087) (lf 2089087))) (node (node (lf 103364831690892) (lf 981886982274367546) (lf 103364831690892) (lf 103364831690892)) (node (lf 13624729795) (lf 7600977391653600460852) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 1022424879364341808) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 140752387751958) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3318163) (lf 122056797290532) (lf 1253509)) (node (lf 96218610196643) (lf 927828389891768350) (lf 96218610196643) (lf 96218610196643)) (node (lf 44535388872717) (lf 9371927876426256826426) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 17181925598) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 837756401169678366) (lf 999913478834225208) (lf 9731956877)) (node (lf 131403519221903) (lf 918829986595848236) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151123) (lf 124809469067276) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 846767998940528654) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 1135002772535476270) (lf 140752388145222) (lf 5972959257)) (node (lf 3825655833) (lf 918829986595913774) (lf 3825655833) (lf 3825655833)) (node (lf 12765696388194831515674) (lf 1022418281220735008) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 1153006177068728342) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282391) (lf 963882479503720524) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630279) (lf 8486484157588052852788) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 124806918537272) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211569) (lf 103364428529690) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1153018272367902752) (lf 1335429)) (node (lf 8191210140077751713934) (lf 1135020364855738446) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466157489772093574) (lf 1035940071326974006) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638241481) (lf 124809066823768) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476787339) (lf 3228009) (lf 122058542727206) (lf 11476787339)) (node (lf 11342766245) (lf 9297969747952281223198) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 9298194953222417596492) (lf 1695823) (lf 1695823)) (node (lf 17248936145) (lf 999900281741705228) (lf 17248936145) (lf 17248936145))) (node (node (lf 14161207443) (lf 102263507337260) (lf 972891881338503248) (lf 14161207443)) (node (lf 97318457376912) (lf 138546787041324) (lf 97318457376912) (lf 97318457376912)) (node (lf 14497120404) (lf 140752723230734) (lf 14497120404) (lf 14497120404)) (node (lf 17248886969) (lf 1153035863346249742) (lf 17248886969) (lf 17248886969))) (node (node (lf 10671579275) (lf 1144013270325116980) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 8486430111093989425198) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699579599) (lf 1022424878559035428) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326221) (lf 855780696290361366) (lf 3326221) (lf 3326221)))) (node (node (node (lf 565253) (lf 3260743) (lf 891800693324169248) (lf 565253)) (node (lf 12013854883) (lf 1035947769988956250) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 1135026961187029046) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 124809469542470) (lf 1958125) (lf 1958125))) (node (node (lf 43433863667727) (lf 3187075) (lf 103365904924720) (lf 43433863667727)) (node (lf 3959775243) (lf 8486340030305348829214) (lf 3959775243) (lf 3959775243)) (node (lf 122609439694991) (lf 9298194958719975735382) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153052362329948336) (lf 122055186677772) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1482901) (lf 126450682658821) (lf 122059079794758) (lf 1482901)) (node (lf 64325255864357) (lf 963883575726948396) (lf 64325255864357) (lf 64325255864357)) (node (lf 122609976631495) (lf 140752723279892) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056379) (lf 855775198597922836) (lf 2056379) (lf 2056379))) (node (node (lf 10805797005) (lf 126452897726518) (lf 10805797005) (lf 10805797005)) (node (lf 1144019321196232862) (lf 963869282075590708) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 193519952724000) (lf 891803993939427366) (lf 193519952724000) (lf 193519952724000)) (node (lf 3293463) (lf 1153029266813255702) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204817) (lf 3178841) (lf 1153018272636338212) (lf 204817)) (node (lf 8412526037914533249156) (lf 1135033558256893957) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698520779) (lf 8043708259921224646714) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 140751984681048) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842271574514024582) (lf 9060139013) (lf 104466222612536) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 9298122870339612098590) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436448785) (lf 1022405085738827788) (lf 5436448785) (lf 5436448785)) (node (lf 2023635) (lf 1153006176531857422) (lf 2023635) (lf 2023635))) (node (node (lf 963853893275631750) (lf 918829990555516974) (lf 999913479639531588) (lf 963853893275631750)) (node (lf 828761849185206420) (lf 1144039658134208556) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1549287205854838808) (lf 1022405086678351898) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 210015244730478) (lf 1153030366190682132) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 18144022454295) (lf 1035930175722176517) (lf 18144022454295) (lf 18144022454295)) (node (lf 42336097181763) (lf 8486421107193269551156) (lf 42336097181763) (lf 42336097181763)) (node (lf 1062977070778040516) (lf 124809469362224) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3260711) (lf 7305631313796454940698) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384593) (lf 3490145) (lf 855780697364103206) (lf 1384593)) (node (lf 783718705347707014) (lf 1035914782559272990) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344827939109294114947140) (lf 9298194943326812946490) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735119) (lf 639588119074684940) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 963857190602063902) (lf 140749837140024) (lf 10805715085)) (node (lf 105015105872015) (lf 1135002771930857516) (lf 105015105872015) (lf 105015105872015)) (node (lf 1794259) (lf 1022398488803180558) (lf 1794259) (lf 1794259)) (node (lf 7986798679) (lf 999895883829346318) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 98964972421172) (lf 140751447752784) (lf 12416393367)) (node (lf 12416622745) (lf 1026916379263418414) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 1022424878290599968) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 7231844335302459260950) (lf 3416479) (lf 3416479))) (node (node (lf 122608365609119) (lf 1026932874287022156) (lf 122608365609119) (lf 122608365609119)) (node (lf 47834057990211) (lf 9371972909123995729972) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076843046387410583718) (lf 140754334187576) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424565) (lf 122058542628890) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p37549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc37286db08aa1d8446c88af1092225425392dd07ee154c65d530194aa294c36d8311055a4c0435a81090e4a111c98d530186e21cec669873d198e192c35c8613199e19e4980931fa34a0f1a98ec8d925e64b7298dc18d01114c6637186db0c3a1c9c1a985e0a62f0ae41c553158d160c2a989c38b261615da988c50507b21062987c3d907a6145a986c335066649c2944c73b0d2a4a22985c81d105621d2984c73b0e161a343b453078e6e48021b7c70306dd1d3e39e874ea60b0ae415e824ca6071ce43a753018e6a1d7a97fc1050461216645e8858a5fb13fc2c052fb9102212a97cc18d055a042404452f79056207297ac80b25e722bc44a47f38c7a1fcc40c42e786260b9a978c2b90c794bbe20b85f8a5db234440992eb8e661d6c3688386a49b47dc46151a98e6e49322bac737032646a41c4863b0ae94ba6279856ea5cf1cdc0c985728f0f21ac113878725cb21e42de52e3918e21ea92ac5c324a94b8607d80d8a5bf1944374858686df052c1b752dd880617aa96dc87f24d94b66199851725af0fac01b52d591a62082969c4e309994b4618983caa59f111404452758e7e465c1d2919b06660cd493a51d387561cfc8e947c3917e1f0a91fd23f00d1465e39f8659058e0b248cb481190ee2042966c4f30a554b2e33786b8a5931a2c35f52c7915618f2962c6870ecd4b0e3458306a5831c343b352bf8e621bec3ae52738e7e1bb4199833524e6162295ec73f0b061bb41d3477f8efe2312931c73508a2199493152bb8de24ae63c388c30e8d4ade161865aa56b035426752b387e6124a94ad29510b14ac63768518a55f234c435526d8e6a15cc2b8863324d94ab6399875ea55719fc3af52a98e62199c189874b254f0f2c952c8c5118e208a900c6fd0eb921fe39888d111aa1e1c3bf88c310da48023c1c78310fd4a8e08d8162a517199c9458758a54314042818036a53f1cfc1da876aa53b0abc18f529b8e7e06dc934455584ee0c3a2a7c5550dbe153a94cc681252f1ccc37e875aa52b22f446b529388ce118c01b47458e661d14948c7f5251f1ccc37c86790eb517be2e185eea51b172434784170e1e1802945c7f50e954a261d98768a50f0a9414f85e0a50b17242e68280914b21ac452856f0da618f2941c787114a18f2453c63d05ca229c46387eea50318f446188d3114921ce3c18872a4ff19942c7927d8e6649e43a2927b91861e1c43588d123ad49e622a867f0e661b14364875923e615ba93bc8c710d949d6235927388d200da938c46108ba00da8f9d1f310d949be92c88d6a4db1b3c3ac526b8b96173401b52698a0a165c2c452678df61d62421c8af1085499627e8552a4c723543bf886d11a21e1c461858f0e8a1b242b752618b8e19c42f0525f847e0a1a92ec0d505860ec4185525b817213323fad24711a11e163c287f48f031ccc3c05259917a224a92bc2bb05c9495620185eea4a7064c7f25251912a22bc42d4781856e1e02927c63d10e21fce45788aa8f031d8446c87810fe60c4c172524d864e0e1a3acc7330eb1492e0d083a6a49321ac923c8d31185491645787f2a487037c06e802b00fa0572920c27f0d220a0a91fc8ad0f1d48f61e9841aa477011c04d8489016d48e602b82a105de09fa91bc5050b05046608c81170ddd48d6196839ea4671b84376854c8a6314c429b86eea463010c0c28088a45f17cc21f9216a45b17242fa865aa45708dc12e522980b20f5c22d8418a44f171c2e583f4a44b12ec1eb8418a44708f4165521fa43e488420f841d09660f4c2495221887210ec249521f8976464a90bc057242d487602b82a30111486e2be865aa433117c32d5217850600d420e521580b210fc04452138e7e0ef2908c1bd03820d82906c29f2419483e0c48230a41b015c11b8282a417015c1508284907322fc41c5209902a231c3e652078e62480c2b9838910d61b2c902c78711861d32901c7311026206c3c38783118621cc900c5710ae61b24316874c8aeb1b5c2ba51ff889202228fed1f90e9a47ee4618787102622c41c386390db147e6314862f0db20e1c45a88bd102d06d634b84d2836306c40da8036a3ef234c40951f5a39616e28f9c77f11a947c626b844f090146568ca8588a3df104401b51ed89ae16f28d9c5c10dea198c8d951eb865a0d823aac7390ea947a610c82f3042d479e2dc847f23cb15641ee8516a3c7171c2ef51e18f7622ec3d251df86220b5a8eec4ff23b71cf422f8586a3b304fc0ea51d78e6619fc22a87590d9e15ba8eac73923a719d43aa51d191ba473e1e588298f0a20a28e6c4430e49472e8d18878a393052c0f351c78e9618bc1c351998e7a46628dcc73d237147162e383f30bc9470e37986670e8d470639991c0a3771ccc8dd8787118646bc40a877f11aa47063ae875f0d8a189c3a351af87121b2c8d751bf91aa46f64638814a3771ccc40988d107121b443ae51998a0a11948cc51b98a0a11942c351b7864a0e1a8dac5c12367092c2ed51b189ae16e28d7c38b0c5e1d1a8d6c73310d621b43c3877f118623543a286270eb146ae3998681056e1d6c31e88d5118e229a8d4c73503260e2a8d3c3130d020f1c3ad91a59042468e46988d0a343199c3a5519f827e0d728cec3730791466e2c386ed074946662c98580a32f161c8cac50b0a1a00da8c9c3d7084146462278403094d) (ReplayFast.packedGroup 6 0x25dc33f89c104de1e02449c5c7265d212e44988bd108d1d7e2718a1d0cfe1d5c26a80471c8e113432c864d0ca2117c3af8a61251e23644578849115612a405c884b2426294c997c61d0bbd484e53086f90b82484c4bb89450cc646aa978c07500f20c7a909c5c10e66484c1d889e7128a198c9785213808a011c18586b522b644ec2ea9070909701dc03a890d046216b411390528ebf19fc39986130e0e17e41fb84a71096220446d875e9c8f0104023849a86a7391c1a952058ac61532723c043008e1b9428e4d5d915e222a452d205114932ae2c6928a90a319e42f5478d91761e34034476190a201a2397c3f709990d4e36d921319561894325872f0d7e0d4c3b08d5d1c8e4cba995c889117a2322731c17f0111395617782809c8f39ec6e787289c6f217c3dbc8bf0f6d37fe97988709b9f062471b4d5d8c96197c32a805300b213346e787231aba391c6ff48b3918e22cc36c4e479caa391c2508d229bff1b9402a80590db6154c5088e630a46391a6aec0551ab9373e32a80530c96016426680550e7a1cec9958d5d1b9e0d9c6ff4dcf80ae373a995c9b7135e271c6c8c58d24f91e3e3c780688f5b23043d6472fa4260d4c65587611b22180c397532780d202ac6cdc7970f151cbe378865f0b821cbc372851707ba175c44488bd11921d1a6c8c6b50e46366c0838dff1b2237a26cdc7230d6a18946ff8de91b3602240c58d91878636426cdc64b00a6195c02b830900aa37fc6f48d5d1a46373c1b382e112ad2056086814e8ec332ac30986250c060d4c909873b0e5e1b6c32b864b102a1afc6cd87290ec24c9c36d87290e7a1cec274932aa64f15ac04453258302056a90ac41d09a51d862e0805300ae29b453183090cf21be44bc89c304de1d842f64e29864a0c9c5e24db986d6235c404c8bd1011366e65587230c96205435f86130c4a0d4c90993271b7201bc0c293351b360a0c01a8e290b9e1b9427192149c534cd46cd8e2905fe4c92993c64b102a1afc27480fd00da32ac39186130c4a484c992ce290e76195c325873f266a0ef41848283006a106c73b873d0e761b9436d82110aa6169a90ac3f50a3536e632b864b0112487402983091b7136be37a88b5917a22d436c48639176218a3d0c8bf0f41366e39d86570c961cfc1848307077a084c73b48159956184c312860306a6484c36d86b51b5e1ca4993921500fa0dfc0bf85cf063e098c6cd8e2905e620526cdc73f075e2d846cd8c00902b170439786e50db61954325873f26724cec40a9324a6731be433c93390aa51d869378760a6771be433c84cd26730fdc3b0926f0bd54c9639f83af17e2366c5a748158df219e43b088d911aa22bc4638895102a4b746318b45185a4c7615c91a8a42b189430986db0e524c9c35a86030b821cbc37286550c964cd418e932501124854179805514c6154c26686790df24c7451953358e761cfc1dd8e289b731cec39f83bb14c625e46dc89c2a6634bcc40c5327a6621cec5dc8cd514da4c9c62653318e7629b439f85cf063a02245b2837f075e098c6028d9b8496366a6d7ccab0d6a184c312860306a61704909873d0e76195432585591b5e33345368cd51cee158c2b58cc30b4e022427980fb063a13345dc83f70cfa494637f852924a217aa98ec761263a287a3cbc8c10f2d36be65586b50c26189430183530b82484c39786550c9636bc73d932fa66a364273dc18b1c6f04140444daf80a6016453184cd0cf21be450f876111b222bc44a92dd0ac628ca655c35324261b8c36d864b0d761ae43938cab055a04249988daf0112487402c85fb265e298a6d7c045008e39ec6d785d51c6d4cc618886db0de2197c39383710e5e0f1c9528746a65f39ec6e785e91c8d36e61378db8a4271b6c32586230d7239b6223872499fb041c044435386a6385a655c6db0e4a063439343538db60d4c39493311956062c6c84caba6621b6c1a987270c4618949098cab1b2233f49978e6c99fb195432586bf1caa33f40828089242a014c72384cd1a46128450b53318db60d4c3938dff26624cd299bc403142d4cd672a85b51cd94cce3cb88c10f714cc635a83c31bd14cbe39e858d147213b42c88c94a65b15ac394532b8ac6169c73b4a39947628e4044532784de1cec39f83bb050a36e21a9c3530e464c9a994c6e50a311e3e3c78129115a1ec2993c6e50e7e14641aa83ae90a31e3445d885099fb395432a80470082125c71b8cfd08ee27ea1a9d21319561b6c32586bb0d721c940848447031a0d4c73d532186720e021a9c2ad0e7e0ebc18f833906a636bc14b93211c514c9632b864b243a0224991c053061d4c8616e873d0e761cfc1de82f305de07746918dcf046a4c8467e8041011239b42c68a3aa643012c01c808d01c6030412887a50fa722ec3e9531994b2297404452138e7e4c641d74cab995638a439d9212a60303f40444cab9c52192c397873b19a61cf4663873f0db64c0439487270c0618943118613199e32ac35f8a5514a615ac044831d077532ae37c867914aa294c9908cab09c613a464d80890b1611442b387611976235493b92e8a6431be433c85c30ec22364457889525ba158c65d53019c522954529864b26021afc35d84d50c060ac431186130e46333c991808909d232ac99082111ced4c8e39f837f075d4c8639d8cd30df219e42e1873d198e)) (q (ReplayFast.packedGroup 6 0x263c32f86f111a21c1c948899491a31d7c1e288a5147e4d9c39880471126263c378865f0e8e230c46988d100ee01e41c08727251e184c4ca4a3f8e0a4a22452c339114a28fc1d78e14947f229436e85c90ebe1bcc19c83c5008e224c03b807925120e0482b4a2d8cca4a42452c33900ee01e445283af0702389a400c8010fd322bc3f448a58ebe1bcc19c83c5008e224c03b807906a60b0c1c08f8d145a1b843828707073e0e9c92581c1114a4212516c077067201e41c08047112628b44dc837321dd28b61e2928900ee0ce403c83810ebe011c4498a3f0e4e184c5164a3f80ee0ce403c8381147d3e36379804711260ec41d991fd0e0e1c24842801d00ee01ac0ad8045145a27144a58911146a0dcc125814b1f1947f637980471126403c82bd057210b29649ab8938a0af28b451f500f8d16184c2fd82ef26a928b6379865f252201144a08a2d26c1389e021804514cf41ac7aa833d21cd28fe02289c5129628b61b9824b20c923b61139012914b197c3798045008e2294948907126a2092c3098940914b01144a589110496089c80743c58ebe011c4498353078a415c713806b00f24a1436e85c907760ee49628a1d0b4a1674452896d1372293c1378dcc914b01ac03c92850b921cc43788dcd114a25544ac897312ca299c4b448a58e62229413789e1147e23b45165057878a421482b933f12a1415e0358079250a17249b490571b9a09bc1d48994a0af17246da905704de2652842c3c50b921d7c023889306a64d7c36e8077067201e41c08047112617249769087076a47f4842839326b947f603b80750461421602180451a6334c46cc833d1bd52256125894a878b1d7c023889306a642141e288950eae01ac00f807904fe0eec9ac90a123fa1a0439887ed0dfa09bc3ad8a4f11a2197c95d52d58d121aea44ac3c5008e224c035801f00f209fc9ac806b00f2007c13f889523fb25b44b990998cbe1bc494848958e62010c0228895132a26f419686fd06be0dc48d38940a0bb08841e45057808601148f54895a51e236445788950df21a043f6826f20ba425c1d4898e8fdb26e43789360878b0f140358079003e09fc9ac804711261fb438292c5210e0ee410581ff26b9299e193870109e616348fe48ed864e13cc2c6870323f9229639889b9137a26d44d689a50cbe1bc433e84550576163445247ed80d601e400f827f008a011c4e2897b14b2299c1dd89ed0b8219f4380826f2132415c15d85d523524cc42f643c580d601e400f827f26b201dc03a88ed04420f143829087076a08c21e2c043008a27144bd899f14ce0cb433e826f06be0dc44a582b706260b941e292d50fd923b69b38705210e010c02288ed267a2542476c06b00f2007c13f9359008601149b4933d132a09bc80d83b5044e23b29b4c043008a4cf44bf53678086011499e899ea10b1d7c023889300d6007c03c827f26b24d7c8425365a34a0f229afc077067201e41c0935ea6c71f0c0cc535f80d601e400f827f0de64d8c4b6935f12e54d8e379873126c21bf41b991a7211a09bc4a05361937226f49afc65f252142160358079003e09fc9ac8047112601dc03a8353210a4bb438292c5210e07fc11852ed80ee0ce403c838100d6007c13f89c512f6296482cca6706460dcc2e0867d0e0209bc82c83690c0620342f6882b113142160358079003e09fc9ac807706720e041a992ed26be27141dd897b210a299a9afc705258a421c1dc820b26bb010c02081d2a6b70aec8d447498e621d228dbc2bb236d4bb6023889306a64bb43829087008601049ad839303a54d6e021804103b54bb69768a58a6b3184c3838a42a6af199c9488a4ea6ab184c9a9c6850d754bb603a8079063e01144bd894b0626092c82f52478e8e491c976534fa69e443a9a8d15b0baa44ea424c8af10914d3e2ea9102a69b089c1e452b9a572204a9a1c8cf10520f1a948c73125221d1a445c24b11154cee125933a8ebf011c4498a530ebe4d349a189450c06222c4e0534d928a011c4498a5304964d0e4cc8047008601149a1875f008e010c9a5c7230a3d4d2619b86eea10b09bc1b99084a68f23749475345a5ea4ce29a1c35f26831bb428e533f8086011499ec32d07520d82445c6630b821bd419183730bb20d0c44588af10014cee37a85c10cc60c4c15b85d905aa1f9e44488bd0fcd22ae18988aaa6730c8c1b98368a66b193c35f532fa48a2062928c8d30fd942961258d988ebf1d7c0228dad0ebe011c4498a531c6a175473c50a38516372a845c2ed05e60e9a6cdc0691b3602c2843c6870ed14166022804720aa422c2ea908694871a142fd4a1d8b464b123afc0471126294c03b8075003a01ac1a9875f14d61c1496286870e4a1da42ac8a1d121a08c411389c102b6290c0a5856314613de68fb8820948701140238f891efe17547bc4a1d8b8201ac00f8021008a011c03c807b0b3a168c2d283b7148628c450e841912ee09fc4e084f30d0617e4530840304de494482c85d521451d7e3af86df0086011c28e505d8b820114023905d0bda175485248ab856e0b923afc0470ebe287434486b909aa138c39285631462156450280431156484e5218e4789fe1472455c73308a213cc2c5856f10d721ac46988790b711d7e24f88ab0d161ae403a807b0ebe13ba455c07500f225144558a610d0a0c7c35d48ab8df2) (q (ReplayFast.packedGroup 6 0x1cc48d048a182fe0e0244fc05524851556160855491131ccc900438b8e6e0e2a2ebc5c10bad17ae2e185ea849f00f41274251807a0942126c03d04990f8e01f83e287c300fc1f043e5807e0f92057c039015d02ae01c80aa815b00e405640b1807202c20a8c04d02a1053e026814e82a701340a9414d809a0532095c03b0255030602580c0818b012c06240c38096030a064c04b0191031e02580c684e7013c1394275809e09d2138c04f04e104be01d812e87cf00fc1f3412d807604b2094c03b0251101e028840688130144204440580a21012205c05108151d76399875c910f231c443479191a61e42402c8d310091f2e46987ca803322b400c4833915a20ca3efc8ad0fbd1f5645687d48f3722b43cd4881915a22823d3c8ad0f4d214e4568852907f22b441f477991761de241ec8bb113d20c645d88308fbb22ec3ee47bb91761eea3d7c8bb0f5d20ae45d883c901b20ac40648039056200a3f5c82b0fd51f4641587d090bb220442e47cf91021f3a43bc8af258d0f4645e83d08fff22f43ff4837917a222240fc81f106d21a640f886890ab207c42a4841903e2102417c87711451fe643b87f88fc321dc3f047d790ee1f5a3bbc8c10eed20b6460882e8f8b23043e24775917e1dd23ecc8bf0fb11b6645c86d88f2722dc36c479191621b6231ec8a90c790f4641683d080d31e4c034478b8f2201a23c4c78b00d11dee3c4806880331dec00c477d8efa00623bcc77900311dde3bb8018a71723743ac538983260e2436b8733071618ec36886350eb221b646a88c710da15da955c73325550e1e39b838687131cdc1c4438d8e6e0e323a6c7310e991d2e398874a8ae71cd42b945778e6a15da2b7c7350add15c639a85708bb317042ec45db8b82176a9b5c05926d54d9e0299366a64b0154992475b8e761d6a843c73b210d4b8602992e0948717245214fe389c63f8a713c66f1c4d0d4e39c8352a623016498852c58e764b12960c73b2581497e02b925ea483015c92052878b8e4a1a91ec0592479497634b925ca547015495153878cfe499a934c73d24d148de39e9236a46b1cfc91a522580b24892915c29f245548be152922e84ff015c13f428180ae0a02141c05705050a1e02b8286883b016420e442180b2108220dc0590835106602c8418883f016420f519380b2464a3b4c73b0ed11d9e39d87668ed71cec3b5428580ae0a1212ec04504b9161639e85848b071cf42c143a78e7e0e9a2c4c73d0b11160639e85808b0f1cf42c352fd8e7a4bf23a9c7390ea5090e2e6824287b7172c1ed40db80a6036a06fc05301bd18062e4860082bb01540ae415f80aa057a0b1c05502c5058602a816081bb014c06e40d780a6035a06cc05301b102de02080b682b701540ad45e18b8e17822f1c5c70bc517fe2e485fe8bfb17242fe45fb8b9217ea2fcc5c90bf1096e022825a84c70114131425f808a097a130c04504c10fd602383f4873f1cfc1cf43a18e7e0e821d1c73f07450e9639f83a4a3871cc48e145e58b8e17923a8c7390ea14db6029936ca6a31cc49a84f7f808a3dfa449c66b11254b7e39e92dea50b015c9425227808e489a3bac77500314e1606b809f2707028432d538186ce3e8a9bfc41d0b960f64377537d8dde04949ba537b8ca60b2416386ef26f3141c2848036a6ef40c489285b722594dd6329865126e7029c9355371a062439c1e190c2a6df076c0ea8097016d424e88c85e9212541861b9888b049641842f490548bdb19e42f6536d81fa12c49b3536b87ae106a9b4c6dd0e494d9e05080d8a6c3014c02b8308a6bf171c2f087270552403a9acc61d0e494d5e331824b05a94d4639a873319994bbe38486890b92184c977524ba49601642a753478b82170c66744a9889e135c2545331a2020f0c82952ed8df21bec65f51cd9e220b8485045dfa39a177a971c7090e514aee38485630e514856017846724294ae62b1854ea4971c242a7855107b2106a923c46701a2029a842c509210947f60c0817f0e5142162b38552a0af1b84807c7250e4e06341c04fe38d12116c2674fdd89fe1bba7bfc071004e097a772cee51efe07947ee4f8d9fc63e140f28eea9c4f1a2427186be929715a439249078d12188c27386b8903b2074415934691db170c33e870111d9231697188c491db09bc2f648d18d02229639892469027170444287fd0bb20d0c30183710e4d1fb6378865f0e8f1cc43a3475f8b924d623adc705210d0f161e2868b0ebe1cc4023889306a6229446887ed13b624e415c89b90dfa46a440e882b11ba4a3c3ad8a4f0cfe172430987070bf64d5450a86b90bf20ba4256922c8fdb1d7c46883c5114a011c449865f0de223b4398865f0de21d1c46188d310260114023929120e21fb4309935091db1cc43a388c311a6204c023889325221fb42e48707201d1fb63f68941263a2782468c75f078a2294023889300ee01d4020804506a623443829087076e252c4ed89b91272241c98e881311a6208411888ec92970f143af88a506a623443829087076e1cc403b80750082011432f86f104621d1c46188c511a6231c40988231296389c98e88ed11e9389e0218041123e0c9c1c4818f03a5252e0208045123623c4476c22711da0f2c1678e9291a31cc4023889313da29644a589c50cbe1bc495c931c914b4cfc3af83c5114a28fc9b380471126) (ReplayFast.packedGroup 6 0x1a6e353869b0cb5134642087c08997132c268551780a201347e255158b6e461a3cfc3e1103e1e7a009c14d002609c2a89d507025154461578726aa1f46048c385b12315543627f81a30b05542e21f841eaa131b7c28c5507903e1ed2a82c17329cd540e326863f0935540641083c8a9ff46042da918a9cdb112473654fd82364c92a7dc42b0f1953e63798746a9ef0a5401e804d02d648faa7ac7070ddd53ce28786eea98303dca6054f182521ebc3d2479d82421bba033c10d02510196032806300ce09343eb87b30f3a53be095800d015553b629d815ea9d71e6405554e9a91604a2a73c10f0251539640a94e38f7253863d68128a9bf1f5c3d954d5811a5352a6ec7970f45536e0959497029d536603e84eea9ab030ca6a87a2a9af04440cd814f0f761f1aa6ac7970159534e3e18794a5d7025407b80d88dab468c8fb92ea8d9b1b3436a94d18eb252b68df8386a6f311942cd8588a3df4de4a56854d02b247baa67c2a704bd533609f835d06c2532e154825ca9930c8c1b98342a89f1634a2754c783fe5316082920ea987078c0b494b502221e943dd814ea59f011c9674015a47e01a43de884102a2005420254c1812a02daa5fc3bb01aa0ef2a5ed24d263952ee99585d6a9731b441c354b782220532a5ac091018552ce17f83c0a9631a0415d88a4a95f1e2c417860ca95b4de42a854ab8df24a3c9378850a9531b843768550a94f049401b51b7887246daa52c6f317e9528e17980fb063d1d163788744a9431dfc3a4541b874a506c1d0549f85060c22a4ec17d02c1526e07c80dca93304aca4bc7ad0f71525634087589dc7079477154938ffe0d12a48c2c328c1523e14b923ea91b0ecc16192890dc20e9aa45c79b0f61521e91f94869c6f38dc2af548982961c0ca3f548790ca157aa42c6fb0eb9510e0c99442a907046c0ae54818d9e18cc2b7547f86e60c8c1b5547d91b62334a3dd2ad0eba189c362874ca8f3064c72a547782960daaa3ac227239151ce1dc8768a8d721d443992f711b651aaa38c68f0e1e105c2fc546f84961bd42ec546d8c760e32a35d2ad0eba18d4368838ca8d31a04956546781d602c2a32c24b0685518e1d4941d865a5074a285461875248d2a28c3a928a1517e22892e686df09bc1b7545da526196aa2dc74d0fea1d72a05c68f281518de31b856ea8b31bcca2bc6670e99515613782e4a8a749bc47652f5a5ea0da2a28c32d0741513e43f875ca38f1a0c8e3544d8de61d22a25c79111855126193836ea59b052c966544782961c0c9665445864e0e22a21d203071151060c081608db3200c36c543f88b616a2a1ec2a3050950ee0d683bca87304fc28c543786260f1aa1ac4fd0a3150ce2919172a8630fac28b542f865a0d72a16c17d02b550ae0d69274a85306b48ed54278d2e196a8e5c75d239616eaa12c3930779508e19686eea84306f40e2902ca83f23142dd541d874a506e16183c08ec31d84270541990e6236c3ae53cd82764f32a0bc65f0de21d32a0ac2c728270b2495054118e3a503e09f851ea81b062404445ff8e0e17faa05c4170991502622f92fca80f18449455405a5fa19143a754038cce1d1a8d6d1ad0ade18b4319874d28031fd43ac53ffa37e1d729fec6110e4d4fee8d1856f0c661d629fcc7250bf215641fb85288bff18442ff53f190e615c22ffc5f90bfe18fc348928727e209fa9fbc4ff0a2d4fd63fa8746a7e708ec12d53f1846e17829f7c3d308314fb62c893a109ae4e369c688cca7d7164426b917ea5af04fc19792d70a394fa63a3924d07114f9e27e8516a7cb412482184a11de14f8e27e86eea7c30a9413f53df919a1d329eec18507014f6e93b856ea7b30f8440f8068a7af089c9ead04d2086148c7c545df8c3e177a9e9c8b311a94f46161830e8f2721cc3c953cf813a035a9e6c11302b54f2e0bf815aa7930ea41d253c7855a0e02255c45509e6224444b927725f621742bb84ab03ca14ba9e2c30b061a0b0414153c38a52216443753c185860e7a9dfc32507114ef604e80dea6634cc486d53bb905a0f829dcc591276f19943a553b589fe0fcc28b52b38ce64aca970c09d25c14ece04e80d8a7631c143b353af8ab21cb29d6c45f0b014eae3389302a753119497e53a789e64e962c59312a74715c490192491ca94e862c8939f8cca1d32945c67325154e762ac92e8a73719cc22f92b2a73349243a448c189ae23029cbc6650b1e4c5c9cad2490e994e4e07e80dca7232124438538f8d264b029c6c7830b714e1633a9302a62f13cc2c7931388a215ba982d00d03be3f5a974c2270b754b761538262a5b311542b752c788a215ca945c3f323c5490e2a7854d0a12056a90fc5050b01485638292018d261d9a423c84710b214a28fcc0fb01b9471e15b88768997193426551b787a610728d7c7750ef5469e31f930290271bd440951a1866a4b626cdc0391b35466e39b9312a32b1cc494551918e62471a845c05327094216011921499571cc46554fdd8e7a4652315c62b23f1395639891ae9b9f1ccc8d345df8b8e177a50ec6ff25b91e06340878091a7016490f48c78e7e466a460c67b232117b62e185ec82ab055484248bf8e7a3f7245ec73f211522ee39b91b6902b013440a48518b86214245cc73b143922de02b8e5491630ab46e748af807a4c12456c737262d22a639a92e89147)))) (q (q (ReplayFast.packedGroup 6 0x111c0445689887a0222b43c0912c555a16047803901e605a40ef804d0ef61e243db87c30f2e05340a7819b033257ac05684f3263a4c2c9d2568388f254c2ae6c20f2b995a0621d84b5083159fe26181fd25d51e7e23b879f2ce559f6225967c8e331c6437751e1a3c20532b3ec18b2c3d21862af94e110c159ee291855eacf3062c07c967783fa08c2b3ac48d09dd59ce0778477015959c60f6815aacdf03bc23c966d811e02b2b35c2b1011159a627f8586accf062cb32c0f90461598e2b685a8a9c7062c118481190221efa851c16729c6428ab30c2a30701597e32284d2acbb07cc118565b811a038c06156598316041cb2bc1dd0461595630e96538cd61aeab28d52902b9593e3899528ac9b063490e475b8ee21d6ab25c43d0831592623a83e0ac8f13fc2c149119226244404456458f5e04baa7dc05129f5590e00e80250111590611d8336ac7f006c0118088ac430814b10563d88f602b2b1dc07d00fe0d2c1c05639888e041c277563787aa0fd2b1ac447096614d420c56338e121c1c20e563180a20f3c9ec562f8d1e17ea04dc16f29cd026604c809b0cb5588629c9620ac5b17741fa55a9853e56a2b15c4a1018558a60f282e10181589e0f294b48f1f00ec3c75625879e17a42035623840e4f3ab10c1812905587e02080ff0111587625884b90cb5586e3e4879b01595866349876a8dab0ae436a538f8b3e4e3ab0bc6fd06e64c7c3ac56158b36160217bc4bd098a196a176c2ed05ee196ab09c20529055846291814e85b7043c19e812a85a70b4c31782daac1f10fc2f9936aac1b013c21585e90f161f8413a548f807a05b40268437291d582e2618418ac1300b406b4251851608d4128560785620aa42f0560589864ecab01c4fd0ac6146a001c83f247e000c202560189de57fe337849aabfb027c17680daabf710e426193eea3ff04248ff55f985e20a0401680daabef02440604dd39ba60f0c6f555f5813a49aaaf9c52329870394a6155f180aa046c935819f02b557960728d12a14704340a64dababca428c6d555ef8f6204a2af6c0f7012a035aaf5c0eb011e02aaa67c5c70b9a533aaf4c0f501ce344aaf3c1fd061d579614b82911b255786af08788abc703ac0798cf0a9df1e343c487990f5a53baaf0c7ad025d577e1ab95b6abbb025406d4dcbabba37841468dcaabbb0a6c1488db0ab8f10f4ae355db81c648faadbc5c70b9a56daaecc169029d575e41987bcabab01440268d4caba71b7437485c90b96154c2a884b30835574606584ce9caf57442db85b51cad574672585b31c91573e2e385cd0556097aae6c4b725d5572e2798570a44f4e1491355c9905e1e2aae3c5c90b9614d420e55c5a37a0e1a9a2c70111da09bc9a255c388820fd2ad9c0432b6557066d58d3d067a37f2adfc069103e0f9aadec8d5237a0e22addcd871bee0f0c6ee55b9820613baadbc2a904bd396671f8e590a463552adac2b1070156ce08a809724d556c60d581a7006d348e0268d231da954b631f864706154ebe2af883f10c9348e6918d1f00a2013c78c8efb275e17cc2fb87250e4e14eca9655ad847e0cda9d7c04f1df6014478c8d231a3e4ebc1418031047e150cad6815ea9db0604a7653af80a23c640438083275e3c8c29d841d0066057a9d7c04f1df60a8c15293aeab5f20cc43245438a86152c37755ad810a020c90b55ab85460a0aad4c23704b52db637986f116d9569e19982c7073d4f8630093e10bf156962f282ab23c5568e7539069059e4302ad0c1010212125aacfc7150ddd5676337959b89da03fc24c559981f24f3aacbc6af0d46196aac9d59307491ece305882f0f6556561f58492a4e71bb493955938cb20b1c1648fdcab23052c7e8558f8552098aab6c75f26aa5634150956cab1b1a1430986b8ab171e9c3e446c38df613cc36153f5a7ea1d6236cc24b0db1561627995848d8716348d646c18d8618fc3604a1d8b862872ac4c17d02b9561e376857b232e0e9aac2c58d24931d3492492d88f230c8c3818790ab07105ca38957d0aae180499282a5006209faac0c17f02c149ce2c4846b24e555fe282854caafb105c387854caaf71dfc3a355798af649d2abbc44f094d55d63fa92aaaae70f742eb5571a3464a3a9c5d2f7271555be153831e8fef0a6c07680ab06321e5c3fb556d82120c7aab5c7590c6a0e1a36cd4c906461b62ab4c2ab04c5559e36f85010e4a559622283f4aac70ae4a68556188064e1c46c8849094d557e0a0836aaabb163496c8873119a1d2aaadcf79078d556615c8386aaaf0fcc4495555846e09faa09c6ed2a46504c1d2555388be11a41fa555187d60f6aaa7c3590a3d55360c5954b820e08c2aa4d1a30eb104ce198813306b9187e33984930936478c08186210c3e0222aa3c4ff2871551636f872aaa8725744af942b172d55060d691dca31b17a48c6553f87e61472a9ec50523b554eea9a9324aa7318941e28088aa6f184c20f5535823a047ca99c7170ddd54c60f294d4aa5f0cf4126552d82fe1c6ca95c15f2a53047c08e86eeaa4f0b0413e8691060d547ea8f877aaa4b060429d815c893b04340954495893a191424a552386660b1c1d255218bd209ca420c00501591f8e2f48273081621043f1551f8f6e1f640a6827103ba0b7406b551d81d600e4026810d0f1d546e3238659093154660c480f9259d) (ReplayFast.packedGroup 6 0x5eee276921ca56f1a2c95b57b98cce4fd2bb4c2a1063d4a0e2e1845525051426b5b8e268a0f15442a786e50dd2142428380592ed15ede22f96a4af6b166490057b3a54a0f22bd8c1ad232d4b062ca92c0af5f183c35e529f8e1a168c94f57ad8b3a5eae0d196fa8a1b142c2869769aed2196abd4c66f09c65d5abd3c32d07524f02bd2cf0d1f66078c81b57a389c6116c24b576d821a059cbb656198b4a5862bd0c80510415e7e11081d2a7830ecc9e0476b8e1a1a542d1876aaf3b011c02285e4af370ed4bc657998d2a1dae1db876aaf2f117c24c5795835a0b0c9e4575d8cce500c18982b72eba232abc9c5c30cf6115443b57919006233abc7c68b078146be37286e92d81100620091aeaf1b0684a2851fb967a0c4c5ce462b8e620c9c381862b23f61d1abc5c6510ddd5e26384832d26f64f22bc3d6cd0ddd5e161b8872aa7930cb49e454778e0651dabc1c3b107455e06196972aaeff1b84395577da49a500abbdc1e51e495de63418876aeef0dcc1a247df80ae0164300427184e21f7c3de5775848a090abb9c08705015dc63e28198aedf46dc264576da9320532bb5c10f02555d6e2e1975a8efb1f843be5349806600d49a45769858a0b0401b52b588ca4ad2bb3c3dd01521252bb2c5c30cf621dabb1c5050ddd4a0e33d9282aec31a5c232865aaebf19d4b16575d8fd20b5aaadd55b2db55d6e37f88b4aeb34bac0eb575788b61262baac03303755d4e09181baaea30ec4a48574f84fa5d2aba6c6450d7948663379218ae971c3c5215749810601f418f5747820202daba2c66910ed5d0e156831e87ab0f5423657419f56078c784449195da2ac41378a8c89131224248865aae7f1c242a8573d88b64ad2b9dc6112e731c1c2fd57379e0e40b40f18fa8ae530ec4b94441580b2105401b573589aa1252b99c05500a6087295ed2bd0cb21612992d287050548ce91993250aad5cc601780d8ae5f06841d144ab8cf6100c25585eeab4b1794ad2825aae5b4bcc2f752b58d2e4ad2b95c2c307620e9a9edd26709e64f6c46a480b86d20b94922880aae530b0c91a5593836e564ab93c11302b95c9637e91a323ee1d6431a91a88da34c44912858687171fb446191f723461bc432f93e907161b44b91c6350eb15c8632f86f10bb15c7eb8e95b10b061614286846b006d5c7628584690b015c56b8a8746ae37548c12e535786260adc9ab571986e6437ab8bc2bb0fda5c5692691a8ae271d1c46191f70dfa46a431a93f4adfb230c31a96fca337064c956875d0c6a18cc367919aae2310fc20c570f8e8e5c363fa8888ae17470cb84c7f528d15b6e1929558aa73188ca9c51ef8b4247ba8d0c6ed23410006214800090c305cc4305631884a58c23cec16b0f395836148960ca9eb1724a7a55678a1e559a3f1c42b0fc54dee39f937aa6ff01649bf538b8dfa4e2aad7c4292b5d5b4e21b96daad0b038cb69430d83ca0c32b41c1112d0958a60749682aac30244b14553181c654c2a8ec1692a391b3633f95608c6318c43664533830214ca67ec05519f90b6e0b882daad0f03a4b43562b81d258aab12c4312c4958460b69610abf303ecafc552f82de04a2a6ac0e329a954661589518aa430a44a9045c5852a54ba1e8c5c507a114f60c0853cade712dcb79562d875a1d52b0ac4452c595816232961484130824b024a1d8cf62872b83c2a704b917b637c85ec82ab1c240aa481582ce2052428c6f910a122e638688b8916f0a8445b5555853e5552691c04b1a45577607b95dca7df10e49f743538c860d4a91ec439247948ae022922aae0b1a5c06a830ea7174e2c8d456cd86625b32b81d271261a06941d25701aab622ea962c70525895bfe117822d01115bf68fb8386adf7117c2c256f98c4e18bca68531b855a4c6ab7bc3f5005e02dab7ac2a704b556be0b683cf0a460f94ad7855e8a7b14f40af45338a66057a44ec82d1139005621d84b3083d000e0888150800301442918015000600043de8150ade7083c9c956f1809a05b43c656efa3c60972b76c2910baa08d412755fd81f6036cafe9382add716842a756e98e0e17e2b73c2c506024e0ab72c0fd096e5b8e10493b2adc31a2435e96df8c8a133ab6ec69709995b6e14e96d982f21e32b6bc03f10621e3400583e0adab03ec9e756d388f65352a9bc4b30a6a54dab68c1e12bed5b3e07e80daa9c3040ca7051ff855e47fa052c0a50146196ab66c32f006d01961678064ad97040c0ed56c9806a0972b63c10909dd5b1625b96c381fa13bab60c68908b65afe337865a837306e401b56bd8cca11442c7847e99fb05f467e52c58ee24b12a11c73f28455aee34a83b70ed15ae60d481a524d55ade337845b1fc65ad617680fb21155ace227847ead631b7c39456af8b96172437486dd0a9a478621d841a861b589c08891e0860b0c343278304ad5b19c43aa56ab91ba4ab2b54c5850b0e14142d756a781f24ecab52c5050b2a16028b7c88923921f3c46d4f219e4245e4250916ead471a142fc56a18b0e07cc2c0569f90f2468c9c3521f8b2e487ab4ec19b0f861eaa851c10d21455a6e0b38066ad331e5cb3656978cd61782b4ac08300fe08c2a70c48d016d2046a70883a8f3b0dec408814c8247048c3ce569388f25a460469690a38b19cc8e2569181c602b2b47c23504e15a361e7842507c15a2e012801d030e)) (q (ReplayFast.packedGroup 6 0x483c85a836721fd2e3e6308157157e2e3c05f949b1e4d513e0ab8abf18d6513c7e9814b1821513e0ab8abf044e527482853df90fe4b6ca2792ad10e61b1431393deb12702740dd5411a82e31e494583f32822515c59554118de650445e8589187de147a8dac3dd07e646d463c566b889259aac47cc6b271e3182c46cf2903c63f5ac45c59d2589055ec3f8156b10f19b490fc7730e9d278e2d2921482af31fcc4381571186278a0abd88b18ae487c640815718d64abc8d193a7270e31ccbf78c60b11731fcc43921f1902055c635988518e61b0c93c86f118c2620463c58898346476ac43c5910b1a315c63998858346477290fcc7f258a487c3338b2aa43f055c63585a50b3a318463991ef89e655720abc15713bf61fc63f476b8ee64e120abc15713be315c2aa8c810ed6621446192af2346475c90f8c728ed747bc2c6876ab10b505caab8c7893bf277c0ab927f2fba31ca0abcc610b42055c9628c80b10319ac22d83f32f61055e60886fd30fe31fc0ab875911aa1dfcbee988118e5620e2c69416b10316344f1587f8ee661f63369302a3cb47942dc587b84820cdac3cc1cd093161de0c58089087a111c26557e78efe1d2ab75c5590b7d47ce27e85630aa147be2c6923718e5278e4518b2a82af055c5c7868113bf32042aac5a32589055e0ab85550ed7068c639455582ae063c3b58c810cfe318406a85a11fc6315c3198c110a97162c2b98481a3e622220abc76b190219fc63085a10cee30440ab82890a961354240454b8636035426796e10cb20a94c0b41578ed6320433f8c610b4203544f289e102ae085c2a5840d0aaa08bc044455581aa168410b818b09fa5cfa2a5c5a12dd6132c223818b09d202220abc76b190219fc63080d50b4227844f281570a96132c27497e68a9705640ab876b190219fc63085a101aa27944f08677081a152c04484cf063a195432c86512526605c11f85428a9714ec3b58c810cfe3184206854b1822055c06a867713c2279426a84e901120a2418d84810406155418582c523dd12063b58c810dfa19fc63080d50b423f8c62b86330c4e07744f189df237231cc2c5875d11b2235446d884324ee1e0c240847f274a15cc2de85b901d6023c21784fb02ee4d8c3bd58758992133406a85aab0e719b43378c58b0e30a8411e82e904fd004e3dd87dd002561be04680c0b0db05840ad87092a5161ae221804700a603ec98d586988b65ec627184928f271cd49d384f30f25231ebd888c6b0cf00643e48198af070b0c0d09782b0cb19bcb9586eb261a4adac31c13f06c15fde1b89860a8b3516412597f7119161861d4985f827e50bac2ec4e30d124b2aa13c2c3284d616e27992d8b0b35c849959416b0af10bc21996bcb0ab02a48ef554fa38a0fccaa75853821a1e3abbed77d263961462288876b09f0eb4c26c66d0ea9612e279862aaf5f0eb43a952838e6a4a0a95bc73f256d5d8639e9760a4331cf490c556181ce5582bd1c66b2f5d17be37c85eea8df19bcbd152b58b364ad2299c66328dd047e08f8532aa33014ca8c48c7875606b4c1c88c6aa3f013ca8f448188a2162c24058498cde1aeac23cba7176e100c5d043d581420f52c22c44709dd610e27184c8b08308f4143583f85de5da2bcec6712f3906d606a81b4ad67135cb59583d90f616e2c19c0913065536e08694dab0770aec1c358398c8a1d52c1bd32b0e9960d61e983f4a8db46f493b946cabcf07fcaf3583383ca535ac18c689099955de26b9576af5f1a14bd7582f8b1a164459a55738d7a124c3019572a8bb1a24a2e582d8b1a516ac0fc5170a320fbcc0f582b8cde13ac1f786bd0896147aa36d46d0aed60a61fa851cb04f110caa9582588a246aac11c5590a2d6086221851caf7b5ef4c0a581f827a0222c0bc697302d607691e8552a71310dc3c6519ba71246fc8cd581ba5ee237440d887309e61d643198576b0331a2c184581781aa0c22abed57d1031605633f8758b0231a04c0857c1864e5f02c09c6450c9a1aeac08c67f1741603e34285fcb01b4fbc2fe580b8166067c0eb58098166118424c58078e1e1542c02c17b02bd600e05f8f0eb0035be49fa57ff8d0a1c3c30785f8affb0c9c1c645098d121422bfdc11d02c55fe63268308afef1ffc1a14415882a1802927c5c30cfa493abfac2ad2461512e2e0944b282d5fce02a805304295fc6a4988c8a7170ae49c546379192230c45a92af0c6d5cb6a94816290b75cb442d53c5860a0a949e257ef83461612bf6c17f02bd53f60d194fcae8b0b0c1d5972eaafb1cdc15c957ca43f117c90f557d889e5d12a7ec70f082e55f4a7e8556afd70a9414254d18d020aeca6857e9a3ee22123a8c3ad0ea15f9e2738088aef31154bbc51e38cd6478aab5d1a323ee55aabf2c1ab08d616222f7c6790bdd234615c866711a15f8e192944b29f15f860ea81db012e06eaafcc2a12bf15f7e07c80d8afbb068c91b57db836e48da2c2c4650b095f66336876f260516162cd8584a46f165c91b57d78cfe5ee2beac23126b9515615b831328a95f4e32c8586afa306b48dc57cf8cce5c4abe6d2a5286d5c9e0bd9726af971a049fa57c98b8619f413788a6af8f183ca3857c581aa0c12be1c68909c61af2be0d6f92e255efe06a8fe28a1b4b7c2868586a8031a04a0057bda3e64b6231cc81711ae55aa318c6390c61) (q (ReplayFast.packedGroup 6 0x1634249845f13b1638e378849f0ab227c494793ed11aa272c3bf94170b1a158c4ec98850b5d637ec6f97d913e1637e3b998deb1c3158c2d358df8eae127c2b185a70cda1d3a346c68d0e161f7a822c1e3207e128482258dd8d12191425786b8b1b710f422384c8b1b3184cb7454ed887a53b429d803308310b9e15b82e6b1af1bf499c577584ca5dd2919c6e1246562d637998b4b1ab0bb484558d388fa11cc43b58d18a463f5ab44c0592d11633e1379255112246f49ad54fd8a0a53f2c66c8d5237a5b6ac65c227233962f633e98bcb1931a04452574587625d129cfc58f273d631e0f08f0eb18b13fc3b7581b8d26134ab91c4f3303651b41c688d52e455e2e21d841caf0f1b2c3a352558dfe4952badc73d0ca211acbc352838e7a5e2c2c4457b8dbe15ec3b3438589e61cdcbad838525054a062e0865f25021fb2c61c5db106e23243f658c1919662fe6ae8532ae271bc4b8957118572229645297110d9652b2b88c7590d8a2292300c6610de2163c3a645fb90e6236c43a92f728410f5e30085fb07ae5c42c5ed35b04de4cbc17258bbaaaa09fc151835ab1730aac12e58b786660b1c1d358b586e6479ac59d2a5238562c61d5984caa931a04968989510421b14aa458af859e3e3ac56cf05204e078c7d358ab9f5a078c78557c9856e0c4cbe458a987da147292ac67b24a93a5e1258e96a35b13cc37d91acb14f11542b958a5812e00daa0cd4190ae51d1632f8744b147548ca6657638e7a5d8ac00c6d70d9e1b24b7ed6f930025bf43a358a1808a010c1af55d189ca5742c4fc1a1279101763d7877900ba04aac21c45b308562767818fa503c64092965c68725954d8e0c99362a1ff197c2c884d721fd626e456924d0fd93de698e8f792699626636b8576b12b500c95292d0b11f40dcc3cd0510ec6413a8e3c5c1238d5b1e35c96c70d75609ec1385bcb07343342ea905ead4f07bcb535827918a505ac11c2d901da0b52be9c2952e414fee95793faaf8301fc05b51c78cc6471abccc18f28c55d4e20884c8ae6b19fc3408b86ab9306b4be993c8ab076174bd48e2702024a72a5cc7f5255952669478156a8f321cca3e5421a55a1d7431a94b8a7c31674bcc539585765de29b1c5710dae510a9a7d34f20cd216e0868167293114be42d852ea403169490052a988264f82930c2272551487e37e97c0a3cf5f34a0151cb8d1648628dac8cd28f13206347958298ff1aa432d45ef80a2013c2f74c73a6c61eaa635c66f256d31863378b3698af5d2497f4bd18c3a1b02595c6870e0a177a55fd5c90c15278611391ca93bf10f420e488d844e47b23b7c4650b321602397c7090e55055e4ef8c7309fe22340ab8c7f0de61bc45e88c79027e147459583f30cce315c2c892610e95055e44689df18e613fc8da85870e5e15640ab8c572ebe4e545e883f30dea31e2397c9df18e613fcaa3851917a2071437a96ad18f1055e4ef8c7309fe46d42c3818f13c2223436286c902ae2afc113876f18c246642cc8c6b19021d7446b88db10b21e0c3e785290b7e07a426a80b90d121cba3b7c157157e089c26b85bf0ede61f28dac9df18e6191490f49e193be31cc27f93ad25fa5c748da8c570a3214744f09826911b223462b8157157e089cc3f8c7f0cca16449d092612842277c63984ff0b0e479c2329752a4c323343c18157157e089c4ef8c7309fe14642ac85ba93cb1dcc9d549e193be31cc9d58157157e089c2ac89e108ca5cd24f0c9df18e64eac27f89e113ca161c93095b0aea7135c63052618b8e1c4c38e88bf04764982b9acc6109ae16fc3b7c87923464aac3b78c80a36b591c97e81c5307122360ab8abf044e277c63991dd08be5cd41f98c7930465d4c63f867523aa5d7c0e38bd11656126433184d5236a16fc3c1888caea727944ef8c7323ba27840d381ab24d6502427f873d2ea62f44aa392d70a621bbcc3c9403165561e663588c323464afc3828c80aea70fccba98c78b0470fcc63c89df18e6477427f85592a8e14645e881c523aa31fcba9c65f0fda232c6ae91b516555cd64ef8c7308be47740ab8abf044e13fc595939518fe500c46687830a2e14742ac81c32e6a16fa9cac67523aa14740e7849aa5f3608c2dc51e7919a1e0c465884309fe161c22691e6971f19942c586cf0d8a4e549d249dfa5f232045c78c5713be50462c5926328fa1d7443986cf27494be63b88705171e315c4f089e50d0e177c63c941118fe19b45c78c5713ca278438286870bbe31e4a08930318fd177e335861d2caa4d642ef86b925f21c9aa08c66502ae2afc113858b0de243fc9cb84d7311d43fe378874d118a16f2608c0a52ea52e3e5c7858d0ed631fa5c7d0ff171e055c55f822718221db463f9411119a233c3c1882925d246742ac8bd1287213f42818c6b02c6052c7e887631f6543fe5c78157157e089c640987908b630441de888921fe40dac3ccc81171e055c55f82270ada31842d692ab08aa19fc82788d511b64f6c3bf878318d6504497484fd18fe15648ea944f8396146287fc8d511b61dfc3c194110b7a31fc26a867530f247525c7c15723162e3c1de9154971f055c55f822720a211bca2784fd0b3e1c345c7869518221da4c4a8fd30a7205f4a1c823117a201fc1b9838121fd6256c4a8f2703ca402c0df81bd1d823da4b489897a9165a6ac4ac0f905fe) (ReplayFast.packedGroup 6 0x9841258d711b4a0734c8e4e2d8b621ba4328818f0b0e109c074858b09c202440c7865107ee192405c84d5099a03a4426884f0f421e5cb4380ad03ba064c70c8e2d19d633dc67d8e2f8ec616b2716c6530dd60734c7d83a518c538660ee99391b0a3624701c5390b5137c63b485a69baf171c2e58441321d36ee72684a11c7d367e378865f306d35fe02a811b3149358e37485189a9753740554d33ab16066a0a9d9250ac6054a676d82f1675054eca88d3302a64b7c0e28e0282f729042c68a6282a7054c71985ab329e054c719875b0b55054e71999511a66010c328865302a601540bd81132c26083c9358ced014d054eca88d331a96367c6b181530306061c6bf8e2f0b6638c26cfce33041638620a9d9511a66054c0e58e0282a76544699815319db073c701415383ba35fc71881690222063c67681d7011e03ac0a98d9f029a1ee43cb87c5015a162c0cd4d9f9b3e37c41b399491b75367eca88d331b3e375c15692d282a71944320849b19da38c471995eb0f3216d42d98e2d1c5e38d422396c50e42054c6f85959822649aabd8c6510c825ec2cabc20f0aa504560298114af1717242e5978ab14b17342e5804131494a1615082f1250965561679953811e03b40555951824e6432b11c2f32c45532e3d6809a9b3f171c2e682cf2996367aca5c10f3295653e3b18e34b29b07d41185947809e0a443c45373820a38ae0be98f89a1f06f4089994687fb194432084932981054e3d7817507fa65246dd81531a6604ac19c833d1b3e533c71541539c5600e40ba80eb1a1e012c02187dd0152077432886531c3263c46cf823502a6352c02a820302264dcaca5c16f0255652672293231be238ae1e18dd687fb02a470c9949041638ca0a9c7bb0dba1bac37185c9051e0d9c13a878d02a6108c29083fd26fe38aaca4c10b1ac6043c0888d331a96010cca3c05526e965160cf926ab2871bd43798b5c9a1303940788d08b20b010cc8258f3808663cac9cd93903be078468059418c92194c0298057061d64fe2b1872aa64717242e682a1050506ce0d980570c92194c1d89323036564f6378977c83671bac0d9593b8a2a1caac9ccd4303ca340ac60d8c10fd9045602185cd0b96027408a8036b26f0a9414159359a8e35642f48d4cb2670dcc1258d96b26302140438380b25f1bc49cb592d9b1234ec67b951d1aa938e6c968e38b25764ac6c04e5d885610a472e592d9ca217a46e0592b9ae617a46c64dcd9b9a39e2c94c2a90b9a171c12e5927830a4b4a722c5c90b9a56aa6e6cdcd0bd239120d9c1b32e5564963748516b247271c534826f12f936b673c8e350baa36b20d9c1af036649aab5cc6530dd65ae2c90c20b0749647e0fd920eb23b110c32885c70c82172c24c83f4b2371bac2e385cd075a5332c8cc1070d7d645e66f8d75059e35c2c8ac2a12509644e213878eb2230a5414c8d94b21f12341fa590d8dd21472c85ce3d0b6a38e2c84c5c90b9614ec20e5907845252ba9a1d3430fd95ae6b5c83a4b20b07240de9374b207162c66659018b1a164464c5837b06e175ac7fc0f7011163f61928342b1f719040e687549bcb36b46f282cf19f563e60fb8230b1ef0a9494258f58dba1ba437586e303ee07c49be58f3838a04d40e793749ba7374c6bc58f18b8e1734b8358ef827e0d7ac76c6e931d7110c28c58e9801a54baafac11b2be9637e323864f0d754c062239300b07b41f486d82cf1d85404e8098e93059e407ac0dd051230a16dc8bf57f1a1a641d41678ebaadbf18fcb6f569f8b6a16cc8bd565fafe21d32a02c5630e494b4e1aa8380a59723044258a1ca573188c312808890f318fcb2f4557a2fa3c9425091728a6f46048bb84a11e5101ae29b89e900d6156495c89d52596272c3b9805900aa3f5c8bb94050a4a27649d2858b255e21e42ab52cb8a6e1dac4f452b980d6016402a92b88aaf016402985b92362135426589ce8a6f01ac02c80550a6e276496585050e12155a965c53713b24b2c4f8806b0ab22754a0489cb0b225a7c4e7846525a55a7eb4f91b0a59701ac962488788ca606a29bc53713961634035805900a6156444389cf0996116c26a84d30b721a4c3478879259627c2443c58d00d6016402a8455258a27c433f93db2572275229bc06b00b2014c2ac85370996273c26b84148a6f156426a84158b1a4e7cc1e406b910e273c3448887139e61fc4f498df13b222444e58057004a008c035802724c6639446192af262e27542cf8537082a52644f858e58cca638e2c6874aa73f49dc3bf93a50d924e7ac6fd87f13d2221c4e7855908ca16644f8889125a7016402b80531396164434484cd09aa16e43af8879259755c40ab486b90d64e9a7c6c2271f192246344805900a6116c9694887910e1564c6f89e925961b24362856331ca2754c7185b910fa21e442c91a30a524e1c2018890b1c71644c7158e7889e1b32c72c4d731c7555c4e552cb8ab24fb44e59557110d22464f8868d02ad221e44889e90ee622444f4849f00e601b4443938509dd224644889dd00ae1d7cc7181569123277432f86f100da01bc02c805300aa1a340ab87710ac627542018f191f8e56144ec859d11ee078c1189042910f2774c6f89e900ae1d7c0ab98e30ee21bc42ac93ed13964b2c3378603110e224450e856313a9221e32f86f1110e1dfc2eb941707ba))))) (q (q (q (ReplayFast.packedGroup 6 0x7d40f794a69b77190428a8e310ca2126436e87271a3e062c07f8443008e4874324865330d64bacaee81fb060d262e32085151c62194424c80ff0316011c4c592b900a634624a9cd1f01f21ba44a981830a31254e11881fd1ce920ae0e48498818b054c06289531055343e36e86490dd208c46e081f903fe476c2a98df092a7054c05c895319fa1ba428c85c9093e48f46dd898b8dd219042e385cb08860fd43288499037e161c07f818b31c236c4118495382a619443748107131614640c589532d4208c24a9c6e90a32343c083849f1bae172491e8e0300e2171c2e6825d0dd21464083818b0462015c24f89530e4636ac70e81ff0ac61d6c2d34e1d8096355467b8e3f1a7639bc071842b0f51254e083818b0462077402b895303fe355469d8df91b8e381e1b390a292a71bac1af810712a537560b394da92a7650402b8071063e254c6ea82e11b6d254e2e3891712de254cc9989569c071ba428c818b0172011c36e86eb0dc64df46e0c8b70461343e083818b1bae343c0f682309a1f011c32886e90b0e127c68780b900aa062c11898f51c41343e0fc8e029317054c6eb80b9008e343c0a985150b92127c91e8dc11cb21ba436e85530172171c2e68e19027e01c4515825f131624bc1258da89b8314542e4923d0dd21b742a98651037a161c2d385a91b6307fc3ad482b8b92127c91e8d810942360c6c485c70b9611041fa846f1bae337cb4887990f5e1ba44158d270a32074cb4d96211a8520ae4318dd7008e14546c284291056350c291816d0abd20ae09a813b01720154af89374818b054c2e480c51056360491e8db1096636226d8c5c9247a02e432486511b06133cae38d85190f16c46c3482b82a6171c2e5882b0882375c1fa846f190e33bca6a81dd020e36c46a6817d046136c6b4887990f5e54c4b4d8d65037a34d2643c4411bae041c05c8047190e369602c86dd0dd21bac3719375026a1464c84937c990f016471a88b7833a6512415c153017233f405c840b1b4a0734703440b8c92194437485c9247a133cae38518818b02e40a98c87081620ac06288b719fb072471648b790560314728842b07ee22dc70e4ce78c92190435e48b79a6e194432480b9099a1bac2e485cd19ce22dc71c8cfd1be663c46d1835f067a2fa267ec5c91436011cc7688b099cf394402580b91bb257a414d8ce719fa39240b987a90f1e353c0858d6183ee4f2a67ec1890ca2171c32085cb088633f2673ce51053619442e386410b96339c221818b19fb0fd424c87a901fe63e46a74ce78dba1caa062c6e90b8e172c220810707ea11bc06294d503ba339ca71851899cf03142e385cb08820fd423794d503ba041c064c183046103166eb804b19f210ac0648ce501ce0a6c0628ce702fa07b4aa54ce79bae336c0de8cd90f53059cc2940c581ce11046eb804719ba031466d81e52c4e1e943d787bb1b61031666e80910536039c2158107009602e402a8cfd02fa4dd4085811319b21e3c0b88ce7243a0aa46718ce105c208d406295210fc21ea2064cdd719f2110405c80471ac233740488dc10192017c06187a50f5e1eec6d88cdb00aa4dd4458811319ce05c466c40c99bae041c02380c905ba645467185e919d638ac66e8dc101721b7437486eb0dc6172467b81ff12164bfc0c1937c9ac3375c6b081f319ed03266eb80b9008e33746e0809101921e943d787bb1b62336c02a93750216044c0948cd89b83041c0f28ceb1c56336a6b0c1071c6920ae41580e301ce35846eb86b519c920ae2e385cb088a0fd4237882b0f321e94b488d61020e375c35a8ce51b820314063809103ba337471ac6e9046206f46e1c18b0a31370616e82e131ee338a415c5c70b9611141fa846f10560774a6a8d611bae1ac467d4db1ad36044466c96111b6120ae3d785c70dd21734415800d011a02446b08dd719ba06f40e0851919b21c8c09698b91a6120ae41585c70b9611141fa846f0dba03143d18797015a358408386b11b67483c99682309b6314546794d6199e20734704482b8b8e172c22283f505ba63dc4158dc105c2376415786510c82126407f831e90570b74c7b8dd70d6a20ac01c8ce305c23392415cd61020e0b74c7b804b1b6237446d982991056538c6e14dd1820e483a6b0c10700960b8435a8d61241e37426b0c28f1056538c6ed482b88525b62205c5c70b96360c2208dd707ea337c2378039011a038c05694d50f321e540ee87a1018a0b7420598f71ae60b8435a8d7488171ebc415804b1b1a10ac6b08d850a2a349cb4d8d43081635dc0b8829d0f19102e7228d8d08560fdcc95840b0a4256026b0c42b00961ba42ac96d30a3235dcaef8d71052e5bc49e68d42990f35846438d869ac3321c0a980b909aa35847164e33850636aa6d2c0b91c5935860e68e0a990f02e426a8153190e369471681bf039a3582718c6e90b8e172cc7583f49c5b19442e386410b9612641fa807331da386609a99049b4b357c69984d50ca2171c32085cb09320fd422185b11b0934ce0e38d78990f19441fb86490172135426680470dd219042e685cb031e02442c385b11b4a16442c68c8714261264c048037021638b40e68e191a6658aa716cb410b8e329c37585cd299a2f9413090a49b4b16c43748651031e161c1fb86490172135426685c70c8217347168ca71952646c3aa8b4117ca) (ReplayFast.packedGroup 6 0x218c6eb8e5690c7218c2e581530b8e11141fa80b10ca2190424c86b5116e376c2d98ddc916f218c0a984450c82171c2e583f50ca212643748519026a04ec023898b02a6011c43184450b8e172c1fa86e90a3204eca1c95cf0c82194424c8cfd116e02c435a8d0f08de1724ae98c87236e338468183c31be9340e38f8e6099fb1ad4c888293051a365cbdd8d9299c3338416785b31b4d3386aea8d9b085216cc71e48b799fa02c2431c153008e1ba445b8dd70a3204ec09a88631317172c2e68055006e57c40ad815f26ea034410796ae90c722dc37494390b8e17344c58261016217240a984412ba646dc6708c872baa375c67e81531bae218c05880e50b8e172c22083f508de17242e696910f321e341448e32931722dc3748519026a04ec05881531bae11042e495d3236e338467e898b016203ac01c85c902a61104ae991b72baa171c2e583f508de375c02385cd00a603f401b808901160a246814d0f81e203ac6724d03990e1e243cb80ad19fb33cc2d98cf499c3397471d84371c85321e0bb81691aa1262e68a85b31a2d254e028804f1b7922de72b80b090c700f401c8ce08fab03ccaf2417b807600f469440f784261322062c3c31be502c60a987d5016203dc062817b0396060c07c82310dc707f4707417b9ac603e40c5817b0461102e6ac842b1a9905ee0c58053008e03e422180890512145471886510c8217240fa81fd1316126470395d50d6e38fc6aa8e6f1a7633dc6ef8131885603b43d44115850e0aca062c0f7016203140a981150dc6218c098804702f6016421c840b1b82375c6d246e38dd2370a0bdc13119fe08c40ee86e300e2015402b817b1a02341cc8d90a306ce0e0468546e3826208c402386dd0dd21bac3718dc112a6073445b937c92a738c402386e90dd60764059926b024a22de0fc8d1890c704c402386510dd217342e592df2d4256c4415c06f046104c62e385cb0102347a08ac0470c8233f40e581bd25be072422087551c3236940bd40f781621f540a980f7022a1ac467e4115822a1f5207bc153088a171c2e583f50162011c328864101f203dc098882b031612644c582309057054c05880f71a1d04c62228515105503de35887d48163054c3ea80c51a0603dc05881158dd21c7428c40f78b8e172c058844507ea014c02386510c82173428a8d85022a360c24c843301ee025401b810b022604c409b8d43259e573c0b6828905620a941578d711aee35cc6ba803d06ce08d407a951e822b1ac4058c8b70d6e11046eb89531ae21ba4c8b81150162146208acdd719be35d40768953322e36342e48e071b0210ac02885c70b9611041fa846f01fa35c414b80470a2a04546c288631abe35dc04781851b3602b490e816d0f3235ccc958d430fba08d413982dd2de6362245bc8b70a2a36146438d82916f36346c184351a4e22dc66f80ef19ce34cc0b881731aee61ac6c24d3392a635c49428d73009e363414b803d0f121eb469994e71abd34ce07d96231af522de69388b702e205cc6bb87211b0922de02985cb0b9a011c04a80370216349c6c18d8d12a635c437486eb1c5a03d46ba92851ae608d445b82dd1a6657d445e8e3502561eac3ec95211c3a360271ac3391af21dcc1d74d338dd21bac6998124916f014c2e585cd008e025401b80f70dd21bacaee80d71c6a22dc0924e358c9219442e4820f02b25dba716cd8d12a635c414b8d83086a38b402985cb0b9a011c04a803702161e3c6934e2d8dd201440268d811a86387621c99090a31254e6c680530ca219044a999291aee0a7470e8d2731e238c401d8171093203dc7168d850886360c6ba80f51b1a10d402385c90ac615ac8db80891b020a7c028992b157d38b636e85590e553876c9486dd3275254e02980470dd2171c2e5844101fa0fd44a982a92b6e02240c6981e92a717247038d810856375c66f80390b8e17346bb98f104c248ac6ba83391ae603b46bc83591a4e05c409787ad328d218e2e385cb08820fd42378dd719be1ba42e48d850a3210dc0bc81151abe477404780af0f32218c2af85211b1246dc25b8d810b52148c1078d428fab03144a98d8e8163145469385c70b960fd42378cdf008e38743d8879b0faa02c405780ed001e35d42e2986b1aed387669380532d36350cafa81d29c070ac49184dbb86b2573a68fc3f50ca21904acd498b8b9a172c02980951b75254e0a980470b92347c221922712a6262c2b191b71c05381e25a923c9317254c4c54dbb806e1ba437581f503de04924c5c6410a2a38c4328849901fe062c32485c90ac6381c6dd49538a2a38c40c586490ca219042e48953131612642b180ff1c0f46dc26696770991254e39185151c62110c08392270316254c32084e32a72015402980571a02342c6838367135d347e0a993691c0e546468f4e078dba1ca2687c4451057194437485c70c82172c1fa882b0a31254e4a98e071a3e1104083849f0b8e172c1fa86e90a32060c2e4923d008e014c6878e749c0f254c083818b0462254c02385c9093e48f422092270a2a041c70187230316077495c805500a6015c6808cff1a16381c6834e038316041c36e86490ca21ba432086bb04625a840bd8df1a6361c9a0bdc5c900a6015c6888d1b1a2e341c2f4817a92a7127c02386510dd21bac32085cd0b96254c28a8e310932347c02992eb012a)) (q (ReplayFast.packedGroup 6 0x1efe2e485cb23c10f9e20580950082262cae68d3b016217540298041012a49ac085805f00c6038405b846f2a260f9c058440b82a61ad435b8e7884e3088c0298041012a49ac08581530d6a17342e39707093e12dc25a827084e702c401f85c70b9208d42ea8777032e3312138c6eb0dba1ba49418153250a016c07080b1007e194c2e385c91b8e36a46b58d551c7e39bc11a8271079e17542f4962515ce331441d820d0eee0e9c0cb8c7884e3077406b82f31c41088e11181dd03be4bac25b8d6a8447054c04a8053008249ac94280e10446036c24f84b7096a371c37486eb02820494085815300be038413895d9029a39641b3968b055a37e2138c1530f7a20fc71f80b12c4a1ad4737425f879e1012111c153012a014c020926b0dd21bac0a0812505e6088c0858153250a014c02f95d9029a1484bc58db706ce386c6f79611055a06149808e1e8447054c17982dd039e014c94285cd0b8e5c1c03087bf0fc2088c6da85cd0b8e5c1c020806101c20d9c6ce8def046a0ab435a818504e60224712843b0bd2386a111c7e11b6a5a3c6cc417b84e205320a9cd0f1a12014c020809524d602c41ee86e9018b04d428e40b182a602c40bd80c51a1e375c3ee412fab761c8473540c58162054c4318515018a38c4111816f02f611bc2e385cd19c2102c1448cd91a6e339467d87990f5e04bcb4d833919fe097c38e8dab1c8a5702672c28905360a5c68f4cd990c605ec672829b19b13386062822302a6218c28a8e3108de02c46708d3719ee571c6774ce18162054c4318515018a33843dc86411c62194424c822308de17246938d13021a5a6c0f187b12bb21e6c2909691236e33ba689c15310c6110c6898e3f32123552689d5c71a9a58846b2440b8162054c4318515018a3384718822302de00ec237805107ee1e242158cd91a6e33ec3cc87af2d3633fc38e8d6d1cde58842054cff9cea356cb108d6e99f702c40a988630a2a38c423782230c82194424c8cd91a6e05ec2e385cd2d22519c67d871d3172379267dcd6d1a365b947374cd999f61c7467c40c58162088c0bd815310c6110c6eb8cd9321235fcc858d1300a2026c3d88cff0b6a37640628e5299ff054c43182230162375c66c8d7f1a26026c3d88ce10f46110cc84990b00a2060402a816f0076011c7258427116e48fc68b828931fd33660a98dd70162088c0b7803b02f6218c67f87b119b2392c6ee8d53009a399473595c73216109c91f829b053239a438f8df699b3054c6eb8cff0f6202c40bd88630b6a37646a78e4d1ca60134ae3990b018b0314058822302de00ec38f8e5119b2356267fc223016233fc2da969b1a9d33fe111969b1aa533860a98863044602c43d6809b0a2a38c42378ce12d3633fc6eb8d131afe353c2da8d529a2702c46b385b51ad133fe4318cdd19b6588467b4ce18f2e1eb46704cd982f617242e682890506372a3eec17b016203cc0788dd88447054c43182230a2a571c69d422382a6218c28a80b11a7234d468980b102f6054c43185151a5a088c69e8723078634ba111c15310c614546eb8cd9007202c4028817b1a5a03c4718846f053610ac6928d2f1c8a1f7469580fd19fe5a4417087990f2a1e343d0822330dd34960bd815310c6145469683c301611f76215817b02a6218c28a8d2d0536375c66c80b100a203c4718846f0442011c0c687dd19fe014c98082a91a520b3c6cd81d302d257d469247dd82a6218c28a8443031a011c90e8d2b0bd233640bd8d2d1c6211bc32486530b9202e4b4882e106121e644ba87dd0112548415482351a51349e43181530b9234c47038d271ac934c668895c71a31349e2e48e072dca38fa0bdc15310c6190428a8e310ca205ec24c86b50162088402385c91a4e014c703928531e236ac69996e52bea39bc71f842b3259349e6988d271a6534de075809b291659b2699c15310c614540bd979f016134c6320815310c61454718865102f6126435b8e749a4f349c0a988630886190428a8e310ca205ec24c86b5021202c402395c72c4234c466b8d1b1a223404215951d053a0a44685964d1a0d34c6693815310c6190428a8e310ca205ec24c86b508de02c40728d312d221e643d7969b0d6e356a698d5d519f233bc66d842b0f520a449918ce29a4f19040a988630a2a38c4328817b09321adc69f417b82a6218c28a80b11bae05ec6934d138b6a34da0bdc17b038e054c6eb8863016234c468985b51a2e35a4732809b2b8e1eacc8587a1116d344e05881531bae34c43ea816f02f6071c2e685c72e0e218c6d18d131ace012c7268e532b8e1accc858e51052e10ac6434d31816205bc0bd81c70202054c6eb88630886145402386e90dd6014c04a928524d6042c0928181321202244a9990b05120abc6a8878f084e10ac728417b820217342e3970702a6375c4318443008e34cc0bd986b2636016402b804900aa02c43ea990b1c1202c42da84271b4e354c6e2828b0f5105ee0588d3302de054c43185150b9a171cb83817b1a6204bc3d88d511abe16d46d38df71cca0a54ae38e3d00a2358e213923e9abf054c6eb8e089ab310ac91f4d51845602c2699c0b102a6218c28a8dd71a4f34dc2da8d389a3f171c2e6825d1b29345607d96229a075a643c44cfd81f65b8a670d8e90159321e087878e93170154cac48b783c25a1a431c0b102a6) (q (ReplayFast.packedGroup 6 0x46f445d83ab123d18262e2801b12ee61342e2801b12ee0eb400d85c512ee613400d85c512ee0eac00d8915003625644a898cd12661d722e2c863114a25742e2801b0086011c468860912d24e5c49148d191a224e43f688c323464a6448d48d1914a257446889a92386230c8d192991371234615b86810b8a1ccc3f692811196230c6ae91a325325d7423891b312fd229600d8863267e229448a896d12b21bc4be78954914b1714431933f0cca1a04468893913b60adc45248d18b8a4cfc33286f111a252c448f48d18de2170433288d1134a182437e982513ad257637886f3135124ce00d8043008e1bec491d60312c9179634298d88b8b25744918045008e262c2f28041008e51bc2e28609125236444994961857663224aec9ad0086011499e86670082011c4ae89c928de18244d8495d8cce0ae4c64801b0082011c4ae946f114a19fc4b049b1939a36444eb49ad8036218c4d68951131e1a04a5c87ec935b218c00d86f32e1625b4a01824b11921ffca6489549353218c4c7498b8cde248a49dc04711261d7c5274925864620d2486c8c3120747dc8d1942091e35fa48d9476ba63e4ab2295c7070c26403a240c5fb2749006e03b80750086011c03c807b0a56580c48188f12f3a18245148a390ed627ec279801b09024e92481c047112626e2478c0470a56006c02088f111f2218c481898f121a27eca378a150cfe4e2c99f89da921b240c4c7801b267e276cb9288c30b22228a481c01b0cce470c37988c92522202452788ffb1ae09943af48f9808e224c52948f1808e224c49c47a9809a1ea245ec7070c261c92295c8bd0086011cb01852b0a3e14742ac84f109fe26d400d89b10df60104023868b11e263644de928f11ae235442c92770a524e9420189a928de26b2478c9b100820084023807b07ee1064294946f10ae26a493b93a48a57006c37e80470086580c47888d711aa236c42c9277237a1e0c3f688ff0ed6182428f851d0ab213c447c8a250a56052c4818933263a5d144eb48f989e2006c37e93a513ea4b3427893a511f2248c98e890d03422722486c4f10dda4e944e4972b11f123fe02180472426011c02196031462006c93b93a7140a13cc37e80430082011c28f84950ab2135496685bf121a08849ae818f0342279c193946c91eb1bc49d048f19112006a45ec8bd008e010cb0188c323464abc00d804113624e1c4d6946f13524e9c72389b491cf1d7c4a048bdae1a006a31ac63505b1225633f93f490c7011402387db8cd6179200dc043008e391c00d8a470fb6282c431876b14d5218e00d8045238a296402380432c0628d427980410b1a1bc432f924928de28823edc01b148e006c3ed899f0b16271403b804500f20e04431837314d65e7452c889520c51f6e00d8043008e218c53597af0a3e1c843ed48638036011c0219603146a20ee9d38873119a639241ac5c11b5d006e00d881d876e1d6a3f0c5912fcd006e304801b1206011c021960311fe01dc03a82310fc224343b68a3f270a23c447a88f9274e21d497b931d11cd1f8600d858d0fc2228c47347e18b1a13cc46192af0ae2063c9ae47dd83ca3e1a3edc043008e4d04c5047d58dbe147200dc70500361efe3b892888c13011c0218e46803b3f6c7718f7c8037011c0218e47003a006c0ee81bb00ee01d4bea45f593b65e744f345c58cbe199c49c44c5811a038c6a5986e88732074b6d43e780ae014c32c864d061d0c06180866f0602545c3358439098a3f2c0278f99060219ac9158f9107ce3a3c23b892513fa0b3c2ea8fa10d523f52262c04f1f320c04335922b1f220f9c747951708761abc35398351f423f547de82cf0baa24ea1f3cfab2a2e012c76983e72bba12d40e68fcb1fa216d47c344399f7a102e21c98348603012c769804f1f32545c6ab8d55081603ec07e84c505f60c04066865b2c1e1af2262c04b1da6102c07e80fb00fe013c7cc9517050a17d42f986bc8817012c769804f1f32545c6ab8d5507ce0ff417b823d04fe545c0278f99081617cc6ab804b1da60f9c1fe84c5096a0a8435e440baa2e013c7cc83e71aae012c76983fd1aaa610417b43fd81b600bc016809f014248b4bb9841a87cf012c769804f1f320bfc7da41af835e0cd4b9542db8072012caed42738b8a537c16d42718a221bba111d15f094245720a9c0b107ba6492085c0b107ba643202dc06301c202c407580e502a6016caf18cd70d6a4a1467c8ce3021633bc1e785e90446336c1388cdd0222077c139840909a25762139c10b19de02c41ee86510a4633dc67984b7088e5802138d6e519ed088e02d80eb02a6039466b95e319d60bccb798cf680b7016c3ea80b107ba0ff202dc05b02a61ad436e86b70e49016e072805b0446344405881530d6a346c2e685c72e0e34142ea804101c2172422382711a024c8c68385e914a24c6c6858367188509c622380b101ca016c1118d11079e054c35a8d1b0b9a171cb838d050baa010403180e100aa060404482a11a0e17a4138883507c909c60318061105e1822111c0e500b61efc2598d18821712d43df405b80b602c41ee80532b66643202dc053008202549358153250a1ad42e685c72e0e016c07086eb044609c406d82dd05e622f420587bf02160f9c6ce410b821602c432886e90b9235046a28d471a9a64d411a83cf2a42055c2c382730fb5) (ReplayFast.packedGroup 6 0x15481e8f1303c63eea4bbc02508be19d44bb96a891eb262c46a877f11ea27cc27f91dd031e50a44e7989b125525fe4cf899912fe26244c588d50efe470c495498b911226ba4bfc025131625fc2da89a500de01b42d7899492ff262c4d4806f00da26b42d7897f0462411a4d6c9a50049262e4d4898b1332267c01289730b5e26b49cd8986935b016437989ad2ffe280c94794a111a926b6282805300aa19ccbcb91db038e06fcb9b49a9931626a4012498b9332267c012805300aa164426b89731f923c6c2d789ad11de1bcc9f68559131526b6037806d00b226d24ccc99f004a015c02a89ad0b22266447e93eb09ae25cc7e490ab0b5e23cc1b390f50e42262a4ccc99f135a19942c8899900de01b402c805300aa26c426b8fc91e3626d611890449363273c486874a935b00944d6939b13e526b601287f313534e6c47d4999804a26a44d889f3135a23ec037806d133126c6196899f0b8e009402c80550b2226c447e89b50b5e28448b98fd10df6148c4f049b58e125d8a4d8c99f0b2200944b989ad8b5e1414ae449a9804a117c0d696a8933f267c4f2890e9317016402a898a933f267c3f9c02500de01b411882270fe616bc4d2c505131d262e282898a933f279450f499992e625fc4cac2310fe519c6338962c931f016402a856313171c242a94977a3aa071cbcb40258b5a00944bb49859f8a12847e5463180de01b4118402580de01b401282310c6223f45098a1f044e1634827463192e61fcc318897f80a601542da8f1d03c63f2a318c9050b1a243a012c06f00da08c40128a13120a089c3f94025804a008c02980550c6223f41138eed209e1f742c58fe513e6474c0dd463180a601544b9858b0fe616d478e8fcb03c618c447d47f380b2014c8238eed09424102318d75f0cea115433f8733004e01c43aa83ab04b647144bf88ef11d223dc48496db057218c433187f292ff0164029919b00d63c84113897b8b62411a4bbc5ad00de01b401280231226292c51189730b1616345078a6d23aa0eac11881bb13e2089c929497380b2014c2ab496da19e41041e190f092d34e9c9c888c08373006c16381b892cb02c41ee97b092bb006c345920d0e0e177c91549598a7251024aac17f02b605842a4952892a319fc27984552f7a14a42d884a6804319bc2f2875f0b920d4c9aa958d004261c491495968c2f185c9a94945a6da037406c84ef013e1a2cb5f4941803659aa49dc0391a0520fe0ef814e880b1e9c41f80c3002210121f2c3cf084a0f9249cc2a3030a0d3c1c04933885a00fc07981750f1124b61e79648925300e4071877a924712d406c491f89fa1c2490245eb8bd6246e42584a69233006c36f87252d620ac4a06491581aa1a5c1d893d091f344f478684a12289239e075966c91a31c24a02486385720c9412586f50cc6232c46488c31aba1fa43ff91f723660b54c1198fd068e0e34218829902e2321a3edd03b078643ba30ac42f07c1178e07380ed1cfd11c60bf986c878b05f408d9670826705b40a7407b858a034c05340798c5a1d2a03bd2af23ee15d203ac01b01124c6ca884047803604248ff8df0808b19ac30e85e08087006c02a8e628083006c09f835d02661bb496b40218cde1a1427586150d71007e01f8477085a4f6200dc01b008a011c00f80210fb625b2010c0750036007c4ac895500861bc4bbe8914803f01dc010804100ea006c00f80790eb64b1413f891b0772168c2d288e7125a633c4944077804201d448f402190c6006c9788313008601d401089db2686269403c801b003e09fc02080750eb61dc496283b904224e04841402190c60adc18980430036007c03c80210fda09fc4dc88d11275008601088c3119e47dc4148387078e0c841b898a08083010403b886314b101de0218075008227b400d897b2e2e271203ad33f0041010e0108043008a4cf403a987f13ce270403c801b003e09fc4bb88d10ebe298203ad87f003625dc1898944804301d4c3f802113321cc400d89510082267c02388930ee2184c4c783c5132a1bc433786a90cfa261448c82b706265d749408471219901d6010807500362544020899f0ee24bc448c831321b901d60208021133e006c4a88045008e180c03a898f0ee24bc448c8313307101d602280470bc5008602380432c06224c020801b00ee01d400f802100f201ec13f83810ebe107447c8923138a416498c492380f21dc4382900f0c0601e400d801f04fe011c4498923267624ec9a289b8924701e400d801f04fe246c9a288e691f301e400d801f04fe1d7c0238893008a25b44aa897320c22452409d6db049647dc40948d1857662f2452c2cf20c918268d387688beb1bd4a3245c587721d6a172c26f24a9088e1118f1485a30c94a6840418b8a18242fa88a5056e1a0418988d1292a236492282e511f20b9c00d92f10086010402280470ee6417c7a490cd1d3a378c6e782d101c602340b891ab08e202b4b22879891f309943af8a6104de2702468c5c50dfa270437c86fd003619b43b9956d137917d6452860906261a042e285f50df22344336979d00364bc402287732ada417c1258a4e91a3298447c875f26ae09943f29251115517d630488a50b8a525446c88d50fd246f49ab88bb0bea62c447c48a5914a1714c268944914b17144a283ad123219b4304801b0ee655b44a0928f11aa)))) (q (q (ReplayFast.packedGroup 6 0x1bf419397252df2101e461874a84eb11442a540178bd2182c44d88390fb2101c00b82749b033f3423b8e909aff0aac158835e9af713a418e80cd1ae7088c35f4d7198462e745f198b5167935be10d821f045a057a6b6cc3113da319a6b3c3a91a0120d619288349acb183c8f14d63b042146202ec4b30b4d002e3ac91bf277d001e10893cc800b002c0048007000a0174a754d5f81f208226add3651111354e1d295230dd60cd469249e593ca46e26a8c11103ca066a6a7c5c70ddd05ee9f88d3c818334f43ae92ad10e65202009c29d2fa5003614680130f4a0304006800f02f535360ff92fe9a970864a5f82169a8f0a9c1ad49519a7a217497d840312a1351638393fc9a7b34f446d88cd0b1a51ea6a0c43b096a5b0a69ec8db255a3504c3f88db0cfe1d7444486fb1a793506c3f88db251e22246244d3f8e0e4fe269ecc3725de30b269dc13f122534e6bb887a29a6f3f8caf697a89a6b08bc10b4a65acb602346a54a5f82720d7a527c099016d276e15782a114851df6027877d13b5293622d95a101f646dc2664a3d844e0f2a51ac73530a128667e185b31f81280684991308fcf1f9c16c49bb8c3a1ae24c9c03d007e197c69b49718e0a1ca249fc2a90701238e3ac88d5237a1dfc3a486cb232120de1d48a4e8edf1c14b5d4483946a28721a3c76d0ea506e60dc987f14bd06e649f86670372286401c803d0906232c46187e923460b641a382b9056e1b14379815712e260544c997a714c90d1e41b8a3d0906232c3f4893f0cce06e450c8039007a0b6415c82b702ae25c41a3876f2f4e49f45324347890600f446487ff0076264c1a38323137520de24188c90ffe232c3f4893f0cce00e401e84ff05b20ae40ab95c9132626ec37994c8890724fc33391c3132604fc41b8a3d09fe1474241874b149a0fcc69a4837927e199cc71476f875204fc01f803b0b1e28042418f4f07e62932241c65f0fda4cac69c41b983722804332803f007200f42c8876f1196210c3f484830c760b6449f476f83724ee450041b98d1200fc0588837147a4864271866f08b6238c24983f307d613fc8ee8a4d0ede06e432f8d3914ca055c4818884906f138c22d893f0cce4acc5268d39106e2324c714d39807a00fc69bc6f10bb534d62c88a009a6700d411c848907e9211e37f84030cf611542798847094d006e00d93008367006c0d94d3180364ae2697c01b2eb534b600d96fe9a57006cb444b2b80362caa2efc01b0bbd34a600d98649a4f006cc3b48c78036231a692c01b28b906c600d81b08a1b006c28645078036141a68fc01b2f11346e00d971e9a33006cac94d1780365c0a689c01b2d99343e00d931a9a17006ca154d09803656c2683c01b23fd341600d95869a07006ca0a4d018036504a30fc01b0c3d33fe00d927299f7006cabc4cf780364b5a679c01b26f533be00d936e99d7006c73d48b1803622c2671c01b2619338600d919699bb006c8d04cdb803649d266cc01b2525335e00d9270990f006c9504c81803649aa63cc01b1fb9318600d921c806f006c01b408980360222415c1bd105529ae1898bae905707044158105020e03e40f88a5314d60f041de839b23d60c2491597a3241929ae0f88a531056041408380f900da01fc04087710d821afc309864714d647ac90883b9065e527a535c01b14a61dc435f866f0d822cacc5c8035065e0fd49a5835c905707c40e0882b14d61dc4382920f0e4d29ae0f881c1077a483ca17482b803607c441592b906fe062c1ae942f0dc20ef43b88728905707c44154a6184de291a52ccea9059e41aa529c6872f1d293e00d96b92845291e92a8a35a4de4e1a518c3a906b528a62e086f5064622ca512c6e90dbe1b94b964a2182d6053202ec03b00b9267e028899e92bb2574aaa4a158e624a02505c6fb2e452816376923293fb1cd49ca49fb8de651624dcc6f1137106e605181b893eb1cfca1349ed8cbe5c4a4f3c0f9323d0f5e32683d693cb164ca7e49e188b6574224ec1670939248e07e892284bf109412f407b88ce01ea4edc28b2d1d275e07296d0910f166444349cd81c661ba4e4c66b18c10c060268300938b07bcacc49c1830a061c39649bd8cde55ca4dcc731289518de39a8636936b1a24b5b49b18e1e32024d6c7352ef100060b6800093531124a9b49a5807e58c23f1c2910fc502b600d844b055e39ea00fc4772dae1e6405680050022007a4cfc0f31ac526663bf91bd064a53e43178386931f1becb7e498b88ca60c24bfcfd31e4e078c828497783be3f4a4b9c19328d64b9a489c4fd0ac61462012c0250d12014c02c80250996133423288f58b561fce02c80550e12158c93242238c7e19142664025804a288c3f98912804b25fc01288f5131e262c47d84d709fe088c4cc897712e5266648488fb00e600a41fa806d0046009c038847b04ba02dc474851d1d2a092c09f88ee844700944bf898b00e600a41fa88f509fe01640298977044526562d79408931f1fcc47a498b804a13fc9d68977931e16ba47ac97f004a01b4011802900e6285c4c588d911b635743c188f5143e25dc4f983f5016e285c0138071132a13fc28e813f04ba24ac4c4824b236611ec23a8e94932b23f4037806d1332267c1188994933f285c013807109fe147409f825d125611dc74b89889333014c02a8fc91e36078c2de499580a6) (q (ReplayFast.packedGroup 6 0x7948514daf9b5e38c476084751d6938c623b847922cd088e3b6870504460624981863f0e7208c4bd7807f070136be8b08ebb08f645fa39cc76703fe1da233acebd08ee458a304cf0109424342111c7390c121db4382872903161ce498193ab0c7e191433a840b0ece1da4b3492bb03fe08c42d4810701f2088a39cc76d1b5d18263b687050e721822452cec709423d7a39cc76d0e0a1ca40c5930327561d4c31f86750ece07fc6a68231039a0eb40e5807f020e098c39c91611d7641d47b197f121f245fc19e847b16091ce63b693ab26061c14394818b0c7e1d9c0ff823100fe1d4c1d6826301f203840e587390e4e1904a9d81cd1a9a19d47188e35114a38ec71c82cf1e7a38cc7c94e398eda229471d8f49219a05c400f48a5914a42ea71ace391c6a42ec8328fa5052638ca71ace351c770a5414c905e9c733da47638f351e5e11e40f28a749c6b05c47198fbf003f10b400f4e338f525a6c21687b122ce3c5c3cd96929c633a447458e9d1d423ad414c842d0f51296652c90c29b2b3d2c7638f351e5e3d0c0b58d949c5b162ca2f4e2587ba5aca710c3eb006d1b4e33382b70e62115434186d310ee21c446592d90d92515a369c6d30d8e492270fc4f32786616a70ec2b90cce5e1c1c34a2991121bf451488d492e7162c22889729c3713c4c444b2b8ee22caa707c20b077138263798a2c9283062408389409c0f162cb484df9a5ee60ea6fad4532531006e029801a9be708e412d4df18dda145a6f7c03b29dd17762ee96c92c29377e07c81fd2c16130cb984ddd82061104b3a4ddb886a13826ecc5dd2455375e2918dcb821a21826e3c7312fc5263e19286f3131d1f760f087dc9b8b1a5cc3a4b5f805a2d7a6e1c23f050536f69bf88c7083936de1928327178d36d62d391468e9f1d3c32296689b535ac428d4da58dfa1be437d8c349b3716dc8024d9781f602226cac3670619364e7b18f390b6e3d92680cd011b26365419e8f6108f23d9a6cad0fb08f243da6c9d07308f241da680ce891d3e0cf474c4b5f80560cda5aec057054a02225adc23b04c1204e192881296a70ae4bfe4b4baa2a46025a1c7030f252cde2ea836e96531c248f94b1b81aa54b2585c26512cb1bf41b448c7806600d419b47438baa10c4a57470b982a0c8c5ea42fd85fa4db432d457188a2162c2b945098c5a1b243a1856e89572594284436f918e15c45ae84ab16a613fc3858b2906de2d7c0d695410b0e2cdc2328665168655d43a548c78ae22d7438588c7165115c6255857116a52bf646d878323d912ae3858b29095662c45ae44ab86de2d7c69e88730e162ca425592db031e2bf4585852f865a14bc9e44afd8e162ca4255836f16be030446a86f31b6915c6385857094fb34f443993a48e1761fc58d836f0e162d7a518c6f3243d286683390df067a3d3249ec19327bd231e2c88db70b1a2cdca148b52913311a42358036901b0cbc12e476f849e537cb4d470b96ba152cb9288c306de2d7c6d291bf1b3515c6594893d118d14be1d482c7299912ae2c6858b16ba474c59b436f8ee24b14255870d271e2d0c2ca8b530b4629f41b78afd25122ca40c98b1b064e14bc43d8571111a510c68045718b1a61f45ae452fa37a1dfc72a93bf1b522d72255d2c5169612ac5a9859d14fa0dbc57e8b1b0a5e2d6c385928916521d7c010987f04ca2cdc5ae94490b221994bf388068a5f2d2c58d92c509562d4c2ce8a7d029616645a187030bce100c2978603143a4b2c44b8b3713921f3c42e852d0ab247740c792a311a628640f3452fa58a2d2c2558b530b322d0c20185e71636167453e814b0e0a252c393841f2b023f1a255c36f15fa12ac3b78a7c89570dbc57e8b1b044e36540c78193291a2ca21b7d2c506de16745a985a31b2e2c6a1b7cb1b14fa14bc5a180bf0ae22d6c137836f1b7a2d4c38084ab25762d2a2b8c5710ebd14be58d92c50b324e3c518436f963609bc380867d258a16542cc8b4b1686052c92a84030a5e226436b880d06dd15c698482dd16364b142b883b90b461674518cd9716a515c69848b1b258a0ed453e85710b324e3c6c98b528ae34c241da8a7d24560b7458d8b430ae202fc6e08f0306e62c2c1968a309b83037c06e802d00fe09fa2b8cb1b0e0a421c1da8a7d168602fc16e8dbd16b617243af8a7d16364b1439d82a304fe11c401680df1daa052c5a5859516a6089c7788189264215c26dec2dd0bce09bca1e8efb277a037c06e8fed005601f407c815b2036077c7cd4db78b1a13fc5a94db5a37a1dfc6d287489b5f07043a94dab9fae56048804da9af5e2c2a6d3c1a32cd136962c8858d166e2d4c8ee9541031e39545944d9d864a0e1a6cdc889163534be2348d2e906f16442a54571961624f42b8870509e220da462c5bd118a1d2a6cbc70505ba2d2c8438d9716520ee49008b43319e2d6cab6866d139220ec5ae4d979b260ed453e4d9396961c0c279814b044e15c4a3f8809104a4672680cd93166d15c658583a90ae20d1c5ae4571875224f438288370ae2063c6804571927a1c1441b857109fa2d2a2b8d79b14fa1634113857110ea1f440f3814b1635359e6b394389b2b052c27981e70f9a49dc9d38571166e16346c9d38516b9361603e838091670c8c39a84f3029622cc403947e913709741ad4839848a0dc41ad47d984fe0a8c15287268a97) (ReplayFast.packedGroup 6 0x2dcc4768bc69027198c40948639196218cc5f4dcd9b9a29427efd36705d93e0eb4894dd13993e060298f8285eb062c97f42eb85d60bd432d4f71a09e3f440f18f249dcf4e343a54edba83e1d2a767cf111f7207948014409879e10942044815902a3b9c7c081e51fbd205640a8edb03c63dc240ac1e103be3b3a202c815080a1ef2939c79711cd20fe088883ea4e31e5cb39526fb11a414a00fc0ef003d49aeba0902ea43b50f490e505182fa414273cc7352f2536de32f8e788e1736dc385493d8b1a24f2002c0eb0009494e082956e9af71a2c6bd495d80ae257241fc169107d24a60258928925b109449642fb813e0bea8b3c20722cd05460b38150a4a31404c5445dd85561772924c6893085011e223804699ef1bb467b45eb8cf617aa49dc0eb127541f6379965e8a1b1cf42864d178cb2345a80dcec3059e41f27cdd01b1f36078c77d4e8db15e3a32911c21d2e66046c01b46558c961954269516584161f6e3ed90caa2bf16842654fd5a1560eea7e2cfc51faa17a47cc4d51812235427eec5ab0b5e3bf623296688fab58cc1e987d49d7f03940788efc9d673acc8be8ebf08ee459217dc2fb24453ae67ee90ec9d67457c75984751d71457e23c847b22bd48ce29e8216a4630684916c1ad0b55489e37d8759252a14b290ed555050e0cbc1ad521387320ef244cc8992cd13d9602c962f08263d92908c80d04c548169829052a3ff03f49e751f3839e4dc287cd4c1210a02da76ec0e901ea3c02130d0f91db9045613081149f7f1ea40b88fa49b0336047df51ed840e4ef28e2c16f02d23cba8dfc383033143e67e690af06ce43e28d3d8ab206146866f9865aa32f110c8c8c40b2c6e13328bfc03105050f6e28e8d6307b53eee3b28fbaa2cf0bfc9de516381ca03ac74151618b22162c5d74ecb9d9641228aec34b075d40968128f8b06ce406a87ec90b04de23ca87bc45f287d43d622d96dc9dd33ba486e50ef872e0cda7f3d125206216d48994f898e464dc2774d0830bd243423bec2350ef93b7686990af21f23f3476e8f1e801b039c0064edd81ce05ac0064ed186ce43ba734cee91da207847344ed19dba077c7684eef9dde3f9c0f28f88a1e30dccb8050e9940e162c52250cf8b162d5a855d5ad066e090418450a5973616345cb4f7785e647e27b9c10100e93b9625f98d49db34bac0e9435586aa1c9a766cee51db207840ef8ecc9daf3b5c7b98edf03c63dda807d83921b9402e37787270696403a7b9c1e103be3b52564cf73159a16345644fe1acce074a7c1c0fb00e925de4bb98789dd33e0c77481e51fc125de4bb900aa137186c044506182d6418204bc097016d424e23080a6a0f348346e1835ea0e71904328849a901b20341ae4e2199ae388416f500182164002406c80d06c5418e689835ca0c30d9c006505983165972828c1f925fd411e37893e8a08b0abc6cb50418542370a81ec4ff2e3a5024c14443d887a107a800d4f309293fb622183f49fcb554c28e4fdda18e0f0c81c4fdb806200ac130825b25165f027e1d6432c7e06ea7e0c695061113165f0858d17b50f6e2878fc085bf00dc64383da859b0b3416f84c4908f055c6368c63108e31d27c9c02d1f253f067b683f4908311ec4204e85807600f401c8e849f7b00bcbaa4fbb87321bba7d8c45b09993d0e7a18295053a41e27cbd0e91f620d9c84d4f93806206ea7c3c50309fe5f827b9c58b0b222b8a7b7c41b1edb172c9a44ec9809a3b2276cced903c63dba7b2c23f006d3d862678f5f8996118c20e4f4f809a3d3a5adc1df1ffd2106b6b8841002300fc3c6879908f658f400893d890831e6442045cd96b609842e686ee96bf2d7c0dd45d5807a175421895be9e9f01440278f969d93013c0258ec89e87418c14b90fc9e7b015c15080889e733c047f981e51f453cd6788903b03c63ee278ec6df0e493c6e01d95e09e2b1b84394479f885a1e7a745cef11d2602347454d9780a6365a789d63f016d38d63708726803b007471a4eeda00235647fe47dd844e1f72771c5b121a936561be872a84a7094c1af48a5914a365276bcfe91de207947c54ecb9e3e078c7e64ec18b6a43625cfc5e9173d3af615382ad06bd399e09f8e67233d3ad62d990d89d3f53fc8294e998b66435274bd0d91d2b16d48694e91b05e1d2a745ce931e7202ac7c54445888a0f4c2058611083539fe2c688c49cf7190c32a84989cf31fb437894ba9cef1a4c4f194728fbf1a443ef4e75ad621462738c35f1afe1772737c2c527060c22734c1e31ee5399e15483609ccb0784b2d4e6386fa02220a8c10d02a1398621587a880cb08d40324e5da7de10641ecc3d90a39396e04680aa9cb30b3c1b74d5980a2356272bd5090e55395636f872682bb593c0ae420384064a8a1bdc36706f5393e0be80f93299390633798689b172054a4b969a9aaf355c6c58e4f0b6a399a6fdc03f27b1355e6ab8e4f1cb616c47334d578ad239dc36d864b0e3a1c847388dfb1cae395402a805700b21f7c6ab8dc91c8217a41b389be9cab33ac72a4e579cee388c39d873f1caa0c6c1dd4e558c96190c38e86bc9c9b044cc024e49a11a0a3485d4e3faa0e0f9271ec2f11c730a8413f4a05866a281271acf6d1fb6078c76b401d803a07840ef8eca801b0b8400647dd9fca1f747764e3383f6526a055d897015505c60b8878e9c63))) (q (ReplayFast.packedGroup 6 0x5b82918c6450c9a1af27afc689099e5b843098f5ea1270b148494f0f9e1e3ffc0f28fb4a4534fbc91495fea3bf138c34496532b8547668a485b122a939f607680e71cf93cb60b681731e590ba611e82e9059500be491802f2d013be6027804b1df14516c638ffe96b745145ad8f74a2f3191c32786bca2c3043cb4e976aa297043cb4e994aa28b077c7da514381c644c66a8958b2c4d449e6439431006d44867878fb503c640e285fd637217d404621f84ca9ed33da48518fd29f231bc4c614ef39de63e440f190109be756a46f99704a19f102cbd191b699db60bc8678ceca23f1b6c39551198dbe145a85fc40b265540ce38886ee9fef13fc28c43d78e0e0f5a7c3cff71f0e16c42d99032a097180ca5550358206025a816cda50eb91436345850ca053199c93a4ff79f0e450c2da90349f532bfc58f8df516c13e1e8a591450b6e40da13bc2c104ed3c1e32383089d7f377428f4a6baaca570c35e400182a600021f5c3eb14d505ee279817a906b1cdc41a4d398346161a3a1c7431a71282e505912e80036134000486d90da606a2edc5db23153a9633c86672e2124a68de877f1c3900060008d0b1251398e1bf8e6297df0dfc1be8a48925324a45f78d39a24e40b42db912097df24a4000913317de0ef48854a6b94d6413a699cd310e4924a60008d0b1251292627684eb011124a69b28001149224a265dc08529b12fbe39e81a303ae47744784a49b10a068c0eb873d11e24fdcb34923b0c8a193404081012aa6187435e48f18d3e23c2494c3bd12511d0e52485b30b6a447a14bc2970e8529ae8be85b7230525ee27f85839fba160a494d0270b664422436d69f209a16c482443eb87d625ec82543eb8b6616d48bc400190da0fac000873f224e40b40bb85b7224244cc89786b70d621a7c35585ab0b4e12dc85f9131111e077424f8f07053610dc752965b0f4224a2500c1111a7123c6355888f8206293a436c3eb224e40b489785b70b4e138c8904863a4f21b0a3f3c341048a011231ac45510da60521f5c0010c6a16342c887e707d6640464686fb141616ac918978303aa4764aa18c1b024e1314a4a837306461bcca4988d68fcf169c50546358002282c2d3923103ae02a42d597830fce2ebc61f8ccd25321bf446c8b5714d61fa431a82b705ae19a464b47e78002282c2d592312f06162c3f38ca3173630848ec8681098a585c1898b3a8fcf000450583eb0b4d18d6344845b09c639046358baf292a1a043c088d904ca49143af82e7236e496a2edd0530b66461a1f5c66f0e7e138c72096c130120fac1638d03006e04d428c405da74e21cc69e400190c6176c7069127205a44bc2db85ab0b4e44cc890849f095e12dc35b86b100ba4cfc78384e3217e3afc89891190bca0a6c0008a011995000631a8fa90a46000466194c304ea324231ac2112215176e43185db18ea320c636858b18b24d7c5e98a0b0b4e3904c4097a907ba31ec59680a90cc6092c8d98885111e468c3f5863524cd176e50585a70b56218c34485db196e162c64895572f523904c058cbb169e0f741f583ef0fce2fc447896da8fcf50e409f8d130dca321c69983608bb7176c66686fb0eba23548de87e717f25b6c5ab47e7a3b2063ca228c3e8bb7282c2d393510b1613cc2ed8bef180a328caab97a91c82334c5b280a907ba198c15c824b0fce46ca5f7c6fb0eba236446b88d51aba1fa48de8bef17c25b6c59d4bef8d12116cbd484e30152555c5f782b92db60e1c5fe86cb0cc6477c4de4bef86de20d45864a49a05616c48144a0ba05e16cc89445db8b16176c9af8ca28bb71bec2fd875d11b223546ae91bd0bb64d4c45645db89e650e409f91d90dda3e1c28f818f06c2067c1ee8a0b0aee091464386cb0c5a095c2ed836e94030f0c500910b21c20be4a1e486390c6449c81685b7224244bc2d585a700ba12dc24f91191e0e442c10582111fee57cc7d448638b1a218c8b08c772aae31c43f688c32346263e4448c0c90c716442c6898f1932555c66487ed118647dc4318bfb23b2063ca228c4090c729244318b58931f4d742c6898f17de1bcc90f8c30931f16442c6898f257e131446a95570efe1fb45fa5365a25a16cc818535f827e50e428f81db0dda0fbc05a919f1cce0dfc044535da3764d4e0c791d8a69703f4c22533f8d3e4cfa6d0c6450c9a1afa2eac0b10baa26946d0530d8d12138c9868e2684a70cbc1295349a6ca52529a2c4990d3e196a678c0b108f611d4678494581fa2512804cfd12ef6402299fc6ab0cb5463e8bb918f0bd242da8b0cc530b2231d2535ca6b16ad42968b090a4a67b19bcc048cf6a6771a2c9e286baa6571a242695323888e5b12990c44b088e1b0213bc2770611390e0588431084a390a98dc9991046467298cc59525894c36b5a84cca60b4bdcb55530180a6016426552f1844e40e2973c335072a349296dc227209d4a7e343929ea31b45d48c690b4a5af089c6ad4fb18d123ec2969c31b063a02223fac7f501814b3e977815680f3163403c52cd8cca164426b88c48a131d2c2848748a4f7163493d52b98d125d3426452a18c3a4d7a94ac21d0726085a949c7330df24f4c9474079b00203042fd88d50ade1dfc03c52899c4e1c74941c66f2f854a06a0b865f13fa232a93dd27924f61d226adc3731ab549f646a80c0a4eb197c1b74c039806) (q (ReplayFast.packedGroup 6 0x4845af437b851e0dea1bcc4291bad04be01e877c802f10ac00b410b8dfe2542058c109088e343a02dc0b107ba1944374864100b6042c1bc8755025e126c31896a11c16054e874858d0b2227e2097c47700b5042e0a9805b0b8e041c22380b107ba1944329810b037a0724b00954d248e04ba2e3c05b02a6062c2e392ff06f2042c3718e188b8f054c2ea871d19cd11de0e4810a86f3016c0e5810a80b7042c09f805a825f04d4640405b825e11dc0a980b1299e0de438e85c7007e17242e5856313be254c6bc8deb1b32384c02d8175052d171e23b81530dba1c840c68723055a1924aef86eb021239140238d2b01620f742e385c91b5a3732375c1530e42363a324c477025e1bac324484182023c4a324c47702a606349e345d58c92190435f447782a60de409787211ba50de670a812f81620f740858de502164a14c3f8153025e042c42098f10b92172c2b189df12a6073c390871d0d6e390c23b8cf1027e13146728d831aee363466f80ef053a0de42ea4ce5816200fc02d85b51b4634447284477838a02c46c38e4b1bee3d0c67a8d6902ea11dc49d4841825e042c0a981870dba210435a8ce4908304bc0858153030e1b744208ce58e4e0d549e3484182a61904981812f0216073c0c3844b208a39ac67881c531e64b7c874858d13f104be05883dd021637946dd81530ac6042c2e485cb13be1c747218721025e02c40e78d7519ca37f46c68cf91bc205d414c884099cb04bc0858dbb0ee6073c6ba81530ac6394c39085c90b96277c2e38ce5038a04fc96f90731aaa01540248f7f21d2350c2c885d49aab04d40e28653190263cc923932315925c9c6aa8d88a0e7111c05883dd0ca258049a5806d31e536ee32486410d7602c41ee810b1b7637960e790729b77042c6dd8641260604bc0e792851bca33b2097c12f02a54a160e292de9ca7190432486bd02a61c746c7ce6b1b1e16d47294d1184520a5a4a9cd11250a254a6bac05b1aea03b466f54538b520ed42d3521b8b3a0ee2688c0510096344225fc4bf01a2486a6a4c4372de1350e6a48d7702d6350a6a4c16902ea35229fcc4a127f131fe6d098308d3b1a7463f50698a92393211ec647047a41a29aecc870a31486e26182dea3b31cf490d4e49a6ba3922810c5ad2a7a16ba80ac66b2b49401e39f93830d5a196a768ced12041366e6cd90069da30d9c80a4ecda1423b447dc4e699f1a3b3423a8e68a29f44cc89685b1224912268ec914e887f042c24440439652234448f843f0085512e1488d58a87f2344309870909fa580c2b1981ca62b0b0c98a540584221f6a1cfd921073d4d4e86f8fa706ce423a749d16326a63a4a9a2c7092d62154a834d06904fd4cd63239334a1371a24b6f86bea0d3185c1434b6396022c841378b629edf151429f8f6ea0c3154c2058516a0ab1c24c9f44618cde1cfc23082c9268940ae2db9026966f44d483491132b462cda811d08f217a0b84782501d85260a641469054a02f50148944f518a9e1544387841a892f19bc91884968a9b655c2a64f3785ba0eea775ceeb202e3e148119061203915962b38565011136e637e8db9252d186630c909a82e73d4479b817320553d460bb816f1ea150c615192409edf10fc7b7542bac0648f448f5427876a1d6a8d0d1290a463eaa6c2c07f1b0919ceab482ab0ce64682244c4890a3d202e2d3912e8cfb1c0433e880aa5eb0c8c1b992f4a83f0eec8ac533b836e4cea57ecafd270d46968d292d0a82b18ec4545413a5a24694a4a540da37a36721b4c32706d13f262918fc8a80b448c2db902ea7fb4c14c1d4421887a108231bc4f30c6d4fe62138760937719ac4dd53f1808a33229efc1f927bd4fae94e86b8a7bf07d42674a358b8619f451a53d98dfe1c0c625480b84de0c8c1b9880aa7a71c0c4924cb999722e9494c8c3088434c3c21053d18cfa515268cc313056e0b525d5d557175533fe0db8cff1a314f3e340831311565dd416a52938b864a4a207c68f081e1864b7442798e0e186c13c962ea78b1b7c28d427b84f6186cb9c53c39cc61ca2956c17f2a5517ee2fd989925594e8ec0093a2a443488420f52818b824a029dfd57d26390fce33983f2a5eb1c0c13792f524a904de09b81249a531a3cb9c4c6bb2621cb20d9c1b3076231ac1f38d28a74b18740228fe90e594cee0d981af07624cec95b539586e6373a99dd8b726750fce1f995a4a67711ac23483e7006d1006022836e87f70fec2004b1b81aa2c6c99d53918fda1d1c333836e9b8f1bcc6e3538d842a12dc10c538385860c7a9c0d36709254ab6ade92ac8c3f0fcc30f48a19142085a6b5cd6b205d402e393837d20154df611f87d8a6f70b1c1998242a6d343b49b48fb4a6571bb49955375806a592a9b7d72506e654029b4c367213d41860739060a6cf191432686b8a6cb38d41ae4e599cb242f2964d52d25914d7ec6e9830a1c745e498a43d993be46dc1ec4b5b96b640e26b5d0e3078643026aacd6b03be35520f0c1e129a94d76147829921054d4e8b180e31de1005e1488016a287024407491431aa2135cb0d532b9a060e9a682c13b027e0e022c3cd050b0d439614c829b21c93fa6154825a8dd71bacc7883609b37366c7f44b4b9696414a93cc2ab242139669a790671cb23a8a93ac2392e0d496e04780911d0540469b686af0d465ad27afcf5f2022) (ReplayFast.packedGroup 6 0x43544d290cd228a14543d58f490f423efc1fc94b48a77025c1b8916521b50f8e8e38e9c812f477c80f8e9721760ac449d8e6523be407c154905f007a01fc043808318c2420c02782892116433480780972b7211bc247984921b2185c34595dd1e02039430391e10dfe0f341f185b3105a43543c4853b02d23e8a303d0dd21a23ba41e78607113a0f8a04bd0bb1276422c8ef901f03ba127c15482b1201e399403f90dd0512389c04b91cd29823fcc78094b50f4a20f4306508b9bba1a248454e65a1ba10d4218842b21a643348688ddd07a61ba249dd0bb23be407c154905f007a01fc043808318c2420c02782b121ba3a74865922121b6084410582131f463fcc780893b086a10dc218842b21a6435486690d10a6a43ba49dc0eb051201fc043877b2d0624ec3d090d308de399424f84eea443407c0b48fa32433084486d520782ee4e228fec1f12195477e86581ff21b5476625b8944a32715247d18111021a464c7f94549a3b205f46f4815b293a436c2a48d52a3b307e486d4b5d88922d728e6c0eb01ca3a74a608f00a397021c1448419079a37ea8e3c1cd2185468624f9626a32706f47a45161a9d25a4a8a2c5152d363d22877c4b327dd43a610590caa17f05a40b78fa3279a3d22845cde9020612342208e99949e19acb7b42ab855e0aac82f82b1217605d40c780b91d323c047f980911e920cf42c591609d330abc110908b1d3a11ec86685151d31422e15782b123e524b67938f17125a3c7a4c2c9851da541e604292fea0e71bf4c164f8d9f1a5e941cd8fc2a08b62e41af5021820255ba808c1ad1131402ec9b95ab0e55401e906823724825ba27efc035083137ce77d83671da9324e6d98105323110763b8958d0d0e241c3ad92c50e7612ec20e937f0cb600cc01a90ee992347f46dd4c8fa7965dfa400d357100217d2646c2590089321681096fa98a31c246c74c199c4e116c17546118e1218442ff85350e492f663078a432b525a5a5cacdf32b520a9cbe2424f8dfa1bcc191837316665c34a0187ed0e8e189c3ac8db911ae23740a487ff101220a4a64834531ae46741498235049e537ca974b3386e61bccb0b83c70c4e55ec4114ac78dfa5f2a4ccc9031332230c46a91c093ef16342ba481d903a27dc5ec8ac71832324c5998c8d2f2a4112599cc930b1a01e4060887f2f323142563c9f719262f645638227172a321464895491665321640e89f719263f7c62883a930992f664fb8c93103a2f6460cd84f19212f665ec8741172a404460c8b330dfa5fdc6e74bd99fbe5d4462849f7903a27dc64883ad068d27de4fb8c511666402c60c49f7903a5e9c5ec481db0fe32446478c93103a27dca138ac697b332145ca49f797b227dc60c8373269a208c3bf9006903b2f646488c5120222074563822726363062822cfdf18a140ce2c6887e991f61fc6488bd91666470c46191a311123062642cc852fb23242642c771190a2b1c11389f71656323c3789895166540466488c51172a0aec4fb8c1923524bdc46e9011191e4a645958c92a02330645ca971718a1321638289f713c65aec6428b95258a1674646875b16560ed460c8c8f18a20aec22a8735235220648e38b32a01752f44fb90078fda2cac6474fdf98321bf45998fbba7fe4c727b2c7091aa920e6467882911961fa416a8839078d3d862c693990add122e8e690ca890b122c242865a9e8705b408694e49dcb4cd41844e7788964d9cc6d4e6f8d123d82735c2eb0d7d17562e086f50ba9394e66c9753006d39461b989fa966b199c3328b349c970ea4a174e45a342446a181d39306060bf2721c0fd2765010e46892bb0562010a70cc193240d016e02d91d88d37016c34d469d80b61a7270ac05b200d19ce02d867288c3016c2304e1380b64ab2705c05b20151c6602d87189bfb016c8084df780b65cb26f5c05b2395379602d90329bc3016c986488f80b6223a6ebc05b267d374e02d959e91e3016c4784dcd80b64b9a175c05b05d536ee02d96509b5b016c7724da380b654aa0aec05b02b9366602d8e6e85fb016c17e4a4f80b6293a238c05b08e1255602d895493eb016c4fa494580b62512138c05b04e1363e02d97629823016c6084d2580b634926c6c05b256d029602d80a49b13016cbb04d8780b648626c1c05b2dcd35e602d95fc9aef016cb6049b580b626d26bac05b2845026602d80989ad3016cb0e42ed80b60bb2091c05b02450bde02d82f68a87016c2a14d5580b64f8a6a9c05b2a51350e02d95349a57016ca994d1180b653ca67cc05b211522fe02d88be8233016c08c453180b614c232dc05b0cb51bbe02d86ee99ef1c249e14cf58cce199459e4cf18cde5632673c6470c9e1ae206cc16302c200ac03e80d899cb0fb412e4cdf872649aa640c05b0e763eea5afd727003929962a59498949b525494b8b80945319ac35e44078de61bc45ee407780ee101a4a9d1f900b603ec7ef4297852e419a4a8c2a520f122ce8a2903890c73f54185404380864aea3bec68127f91d569af84ca8dff464c91046ebaf5248a22c3c58725791ba68ef86c08dc73f8c85f46dd8b1a218a11ed87104791a460718a6486f705ac1bd46538df64f6213dc69104f5194639a8a288c93488c10d46418e0a39da2eac70311650a5e01e829689cb139452645cb8e7e354a2e4c33119ed171e3708f6488ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15247a18fa284cf030c80f804b03060aac133430d8186407c08385491f46148429190d1087612cc87792252c010aae86c8ee3029f4364061901f0316012c155954b029d0aae061901f0a923e8c0e582ab02ce3d220a7c30d0186407c025814f21a6436c23c83650a6a0f7c780860929a90f7e061901f0096599a1b2d0d30186407c186804b06ca483a1e8d30908790d9623c90db0186407c2a48fa30096020407c83651e02450ca6a8ff3093e18240de8e5c861b0c3486143658ea60d92186c0c3203e15247d190bb02d60aae061901f0316012c0e581cd2a96599c7a48e9d232609ae86991611e01099eaa590d2829f3a7407f920e81873a5c75a90d5088e09ac74e80eb0072053c7f9804b217e089c6f48de71bc6436486d962123b23e8c6918f01011a0aac7a4810d2d36362c85180ab0f561ec43d0879b01862734b48868304ce0adc239847d114d0aae0a78ff3038a430a135c14f1fe6071c861414f829e03cc07290d305563c020a7ceb521aa436474a844730fe3ad486a826b031e1454866851121b20c347808091044e012c74a90db029e5c9c7d183652262354424f87c90b521e6c8ed963d2b723a721b2c56d0b52389c564414fa1b2436c75a90d504d61454866830d1e02024402590bf044e148429c85351f464344088814f29ae0f3c21287b90b164eea186ce9705573ad486a804b1bd2111c8ec90da84d73d24087809b0f561e843e190d91d6a4354113804b1bd23a5422390db23b23c0404889d703320b741c183b9219508fe08993ca843717c4260950a812f11bc1e686148097012c86a91df1d6a407a025d1df203e3a5c8ef804b1e02025c00d818d0fb6012c780821321b5081607e8d41096a19bc1fe404b80963fcc102820b21b508160258ff304363e8c10290da8437012c7f991df01720504874821c8097012c09f826a8097086c8ef901f2196181c7d1818f0172085c13582dd012e07746f483d10eca4f7485d804b0f8e1eec49d908304fe08fc13887288097025c13591df203e432c3038fa306ca0f449ee90bb076a086c0258683022202440ee8d5103320aac99982bb012e4f7434191df203e4dc41ef92570fde49dc8de830d235222ec5df43df83ba477c04b93dd21764dc415d811106ce0a3c1ef88bb0f390f7e6f18819135a197498183ae861b4e9c47381cf1d390aae29d83271276495c997983a8097477c80f86071f4604440b4826b04360b7404880e500960774a6194b5061a44c427987a50f461c0c3dd87c50332267c8788327217624ec1ba90830a7a0aaa1e8d1df203e432c3038fa3031e02e410b83650222086c16e809101ca07741e885a7093e52d43d183bb0f8a46fa1e8d1df203e181c7d1818f022205a4135821b05ba0244072804b012e07742b691dd1aa244c4a6b87c70f921a0c3dd87d30a76267c38190bb12760dcc1ba908304fe5554119905f049a00f4a7b878111561de41fc8be30fe2114c27a83df07a10d960c780b923be181c10b85a31f46044404881dd203e148441f87b90f8a06641c190cb1e6e086a135c6171e92043c8ef901f012203940ee889d0f4a1f1c061819904d6532c3dc426b84360aec34191df021e407c0b7803b0122039402581dd107e14ec19390f132961ec413392572b8a1fba133c521093e099c135923f0032108c1fc83cd0832434210dd1df203e275c3d287af07ca288485d91df203e275c3d1883d2186150471d905f04363e8c0ee87a50f7614ec1b2883f0e0604440b487c5012203940258d5103320dcc279853c8a830d64ad4453d8fa600f4457878d070e156c40b90d510b2145429484252199086e90c821a823f044c08f853d0ddd086e6ee883d23be063c05c821b0fb641a40898de912725fb42a086ee9ccb05fcb304ddda3be407c4eb8f490f4a1ebc04d493b86ce14ea41ec83d210624ec85d83670c2d24ee8ef901f13ae24ec510c13f133f061404b838092771e9444ec7af23be0f9480f483d83ba477c80f89d70f4a1eec29d86179f46181e90c90ca8a7705a4a5b42abaaaa417a0f0cf01093e12cca5a8edd21a5025e04b853b1fe5025e0f08097010e0aac303883d203e185c0e486eb0a6a436a41ec6070556063c0f08221107a088486c81d31d2a145486d95031352612241ec60703c2025c1b891f30c2f0dc4041807f00e2021c2b187d507b218643934607812e0dc43038fa30a92185a303c09721aa0aac237837123be407c30387970f5a239c74e950523e63d22303c09723be407c088804d02f20a240ee87b91442436c86583670426420c78082a5053e039486e905f086e00f43c442ab8556436a1f2c09b1e910aae8ef901f03c201fc04390d9055613bc74a42aba03e12cc74b41e183c2477c80f41e187ca3a7407580390a76025c0ba8ff30c0e4344144807f010e077486c883d1e023b0486984ef093e0784a5a87a529f60aac86e483da1b6084c86543e587ca3e8c04b822110790f9604b853b1fe643440ee817504420dc41449371039e3d2401d809b21461ec41b38833133e420c86982a5053e422c80783e5219914ee8fe853a8c0f181c2a48097107b0dc430bd40521b5181e86891df21b6077404b837108de43647d1816b203e14ec7f986071e02084c3ed46079f460a240728607107e530c3dc849f1d2a1e5c4d288e7219a377474e46079f46044402882890a46) (ReplayFast.packedGroup 6 0x1e7470493c9131915be3bc94790add1de636784f30eba498c40e46379496283c26dc7f30f8913660a7802511221f7a241d28f2556286a012c483310a0092241c40100b217943f984ff004a58141059669089a016424184d914d2288c51b840309ae45a226cd47d00aa1e0c97d84d9143628bc33f84d723623f24abb44d9a51e23543bf93b6890701640248a0f140627cc40e88e10e8a120c2018a470d9a40fc14884d909b6641a200c0590bca1d0431b80250b36165c0d198852cd211342c88a0f140627cc40e928f09061b3446e86030b6a20a4918831107950e8e33887410ee2155c037806d0efa08c41d1863708021644c428a0e8c6f054c318c7f30c6d1006037806d046207cc02c85e50b36165cc42806d00e2164450189f3103a59a424186450c9a0f9c301831f0d790e8e2ab86710ee21df4037806d046207cc31883a308021de43f7d417276e2974aab8a0e8ef3232c46187e923ee1de44a789f1263a271a3bcc02700e25e344d1825b129e011452e935712fa0b0c3bc440180b2179420088c323464a3c44489be8803505c45193b70e961d2420086270d8a1bcc4718983139601acaa789dc8c63155c33887710efa01bc036823100b217942cd87ef101e286c94788d50efe18c2407c05900a623e23f7c55700de01b433887710efa08c42cd805900a623e451143a380b217941d187df8fe6169a200c02700e25e3412d84008747016402988913062457c32c83a30fbe29a4520807902ad1f7e3ce8a4b141e1f1641d8a368f3b1be433c928f11c6276493189ca8efb009402c85e52fe6063c0d181a10efa29a48dd81568efb063c3be8a4b13e216349019445138d1df68dd928f206627623bcc05700a61a2c18746e9864a1df21ebc7f31466015c9d38a4509fe0094b0281a3143e59a446083d714c519c62ab805900a61dcc3b885e514da298c94788d911aa212493b87f3146618dc50388c1274e287c4c58a448c6f224401298850b4d185e44888fa8aaf4b143b986170ce218dc02c80530b1a155a338c6370ce21fcc519467194da016408586418bca298a30bc7730c2e0eb452246178fe61dcc31b805900a6155c31b805300b201541d68a4b144e054c4c2938711aa1dfc30b805300b23c8438e928b0fda28ea31bc05300b2132c50f8a23075a284c31b87f3142118de2c686fb09e64fec4618631914624aa1d6d6470346009219ec7070fbd00a6013802900e60eb4338813f067a4d04a6646178a4616c48b546098b5a4a342d5460780b2014c02a881484cf56049e58267077917c61088954888b1654a04870d0e7a158c45f8b29123e354c647844527ed177622a86cb0dae3d822bac9b52511152692491b71c8115069d3873508a20adc927453d8b4a4b1229dcd130ddd14e6381858d0c6d13063438d8688fb11940d1859b18f111e60c4838088e70004229c1bd1fed108e2cd97aa883b55d49d043fd96be07521fcc43d2a161c921f2c66f0ee24b14382873b0b5243dc271841d1bc10f8e33787710eb61cec60c864087bf19ac9504365a4060d921bdc4550b1a13ccc2d8f6110ea1b2c6fc43658aea21cc8da433f832638b49858b52867b4754b5683f4800f1b84003407b813201ea155c563286a04ec09a870902b60aaa19dc1d503b20c3607f8230800f50d400382ab89fa4182135cfab03be40ba133c70d1aa505460599092819300dc1f69014802301c40088f031e1605441338ef1044e099c778822b0191099e0088f0300da3ca490781ff1e2107860ee863082a3649c76340c980aa3b540b4803b00223c0c02c8f1900ae3bec02a8ed500de01c41c08339093a37543d8852328963c8c3918f2a803f38fc094401180ae015476a8df30022007c0a880c91d8d054609f801f00ae01546f98980803f009c038833903c2004402a8ed502d60cf47638f0b0396073c0e28ef11d063b7c76b8f2724b620fca6b87b90b1649ca008c05700aa3bec1478ed502d6016478c8d1d1a42348c29185270a4a3c8c0a88339003e13541338ec70a2a3c5c793842504d63bd419d833f116a3c2c43e81cf1d0600448b185be84d7009c038825a84cf054419c802700e20cf40f0c25b1de9007e0f087b100aa3b5400f969b1d8d007e78f80551daa016478c85231e46015c77d828f02d6348c28a8f17125a20b400f89331d06072477841e180b23c6478f842700ae01546f988df1daa3bec147816b1a4648fc26d84df135e3ec44d5415180ae01546f989811daa3bec1bd880f0f5a127409f8ec6829f07fc31840c990b60542061c6892b71012e0f0804b0186407c1338549029e3ce407c80c884cf030c80f83e31e92030c80f8549029e07847f990db1e7203e40258de929c6436411890d52a0a02143d891d90f3659bc86941e1a1b643640f080c3203e15247d1804b2d2a07040de81bf1e923a740b381290f621e6c1338f01011a038c8b09691015658f4869846f14b24334aa58dd11976177490883ed0dd1099e061901f00964364b3396e521aa16c486941e18186464c80f414f8186407c2a48fa3029e43540b6919304ce3d2486d82ab0a46434486c81e11fe606fc6af8e9d061a09aa0f0c0c3203e15247d1814f21aa05b48c982671e9204a43d587c30f420aac29190d10a42436c02581e10b5215b40cd8d5101165f7c78041e189860782155c2671e92030c80f814f21aa)) (q (ReplayFast.packedGroup 6 0x14c008806f00da016402b804900aa5f6450f88e514c60e1448780bb017a08c44e182271f363e2c821826d04d2050c0a483fa870b1a34531805900ae22e4519840321520f5c1db914085c71fcc1c2802500da01cc17184ef103a48542d2859108ea2402171c385004a555c51582e30b1a289caa091dd13aa063cc4d892e85c7555c515865f0d1a28bc2718a110cf6170c39880530022016402b90b522ea46341f384a30d6a232c43b82b505c63f044b343858d1a009426a806d00b2014c02a80730a420e147e991750a4616e443d877f0802221c1f384ee880301547e9805922ea135429185b910f61dfca0b918b0a4201bc3468053002201b402b807100e60f9c27785a50802290451c861d231910062dc887b24ee1054ae581e511f50f9e271955708010e163a085210d1a014c008802500de01b403880730b1a0f9c382845309de4b143ad9557090612242d48a1328a628e4b5d89d9070a26da244d5570d0e1c142ac802509aa5eb4aa08d8723ba22fc03582b5031e0c841c6881b25ee1e0c46785bf03c61fb44844483aaae1a1c38285590d1a009426a805900aa3f1c24497ad2a82361c8ee88bf00d60ad40c78321071a206c97b8783119e16fc3f682271211114e241921487cf1634012806f00b201541f38fc71f9e16ccc688f8b08a61a34012806f00da01cc27784892f5a552a1f3c58d0e821a340298011004a01b403983e70a4a149c29191871cbe120c2778687091255049da95471b0e0ad426584030946129450a8a508997273c50b89890cbe371a244ca410806284a241c5991122054a1f3c02500de016402a91710b6645dc9ea83e708a71694aa543e78a420094036807309de07846d890f7120a114cb3443a3890600941d18a4b07ce29b42c6805922ea01547e984d50a42148c8c584150b4e224450744838fe628da1f3c3a314960f9c01380712f5e4eac4a7825b13462974125907a87cf162c9c28a0e8747120c01283a309c6283c1f3806f00e201b4039859b1222164423ac053004a01bc02a954b12fd0f9e9d483a3804a01b403984ef310a32140d6806f00e201b4039891100a6015411883bd1e690a2e19e8a62804b00941d1828b07ce04fc7ae43e785160ce401283a3229201648a0842700a6004407480551f720f9c265849d0f62214c24484e0851700941d1914900b24504029801101d2015c85080551f720f9c024802700e211d47ae803b02ce12249fc828b04b641c2244c59122a911d601283a3229201648a0842700a6004402a8fb90996136423a913b0a2a122226cc0e909c2213442787a10f2e589cb48900303863ac223ac47522a90f9e2658025074661f450f805300b260c41f389791386015c850805904de1902265c025074601640298011229212848a043ad8b1e38621bdc2b7146900961d183ad06f60094c3e8a1e87af298c4bc826f1385009602c83a300a614dc012837b09961a1c037806d00e213649c2866f0d7e0c7c6a683b707ae243a26cc3a3004a0dec26586871376016402985370eca136450389ff124e19b43a898b1130e204c4e544d980de01b403980711e26009c12e83a3004a0dec26584d709b261f452a44d989b261f44a344d9a0ea0164029853700de01b403897f1063e353412583b707ae23bcbd7890e89970e8c241d87d14d90dee1d68025074601bc036807100e60dec2418a230aae2442241c37b075a0e8c34389bb0996120c26c89090de223ccbbe88e889b301bc036855689071a1c4dd805700a6120c1d98ee511ee2774490831107ae1bc4a018221254d120e24180590bca014c008806f00da1364475855784620f5a26cc0bf21f9132e47e80590bca286c1d1806f00da015c02980550996273c51f8963135e09bc1188f9a899723f41d186871376285c029801100de01b402a82311dae3b2c8d38227031e03a40e281c731363a2a1bdc0590bca0eb41d184cb0d0e4b1445c859d076a0edc4dd837b135e273c4b19717142d0dee241837b02ae269c137895a86f70dec2e0865f0fda0e1446589b713fa255a1bdc06f00da01c40398a2b14720dec4b74385864e197c3f686f12e2e4fa446488c312ce25ac1c2897489970eb401283a31446132c34583b11376253c4e389f1327a2972265c3a3090601642f299228907014c008805900ae42a425090ae87af014c02c93e50022015476581e309423f1a1d6c3a3004a0eb40298059306211943aa88910c3a0f5c5078a4b14ba1fcc3789397146d0f5e448805300b20e8c3aa861d004a0eb43a0983108ca1a246b993010b3e278c0a983d70c2e2404482992f12110f5e0378d4d0746014c02a897e875b014c02c983108ca1a246b98891260201bc02a987d14da278c0a98d4d12fe243a012c3a300b2015c02985e5004a132c29b8483143623548c7877f0c3a285cc3e8a1f00a60164265875731060eb450940258eae18c402c85e50eae0e8c037806d00a601c403980250eaa60c430e846530fa1fcc26c855711b2235442492770efe0f5c0a99263282e28e22abd28f0eba1bec51744d9940e280c84c89fe804b01642f287570746120c46c88d5109249dc012987d07af0f5c503440180b2505c8ba8a2b266e2942012c7570fbe1fcc2d781ff00490e8e02c85570ce21dc42f283a30802053c01284d911ea082c31b87df00b2014cc18915f089a19642b78a4113f2) (q (ReplayFast.packedGroup 6 0x3467d4153801a17220a7c00d19e505260068cea811300344584073801a338a038c00d19c101be0068cdc80db003466d4059801a336202bc00d19ad01560068c86806f003401b4053801a0222024ced11ef900a68a685b7228d009e3b883a9065a1cec013870d1aa9009e006832d278219bc3ad83b50e0a4b140108d7521ee487467d873b0e0a4b143b8875f0b52241c9bf8de0804b0034379939709e61634398874911922cac56593d31549008e41d8aa4801b61fc0064011a3ea1d62006c059001a01244e180111336298c33c928f11ae2374404882931ae0f5c01189e906e6015c0299617269a0c4448783b10609008e00680492716251a006c059002201c4024800d004e00944cb80230e8a264412d8044804b0124014802500b2003426a86f300aa26fc33c86f900da26bc93d93f5136e18b491b86cd136501b6024802509c628b44d5405980b2179202ac0490dfa2ccc444837306461bcc46b88d50ffe20243bf94c9068a51fc99c91c30fda0a4c11a876e805301bc012954b0092016403686f3005223cc37e85e5121619e4bdc88e880530124006802500a601541278ed700520b8c4df406d80de0094aa58011001a014c02a88ef1dae00a4171899680530034012805700a6015476b8607044e1ac477785e91ef63b840f28fd8804716342c8898d23ba261a008c0230022009401486a30c9a192c0248757004a016402b80530d361a14345869f07764504850915b091617a44ba402980460124012805900ae01b49b086b5301e00a40398149138501ce035894700f220dc49b8deb124d01ae37e8fba805300444d3801113d201ac024802500b2015c49080290d6a2354c078a6480db008c008800d009201b44f489a712b64a6446a8029124101b603686fd064e53444bc8079106e25ac8ee895e80db270c4ab807912c226dc3328d871355008e00880490046009c165806d13d2251c4e1938b0cf20a2a036c011009201b403989a70293247475289be80e70ad40088049111223548de802923522482036c023004e004419e82ca805346f43bf931d00d6228a008c00d27921964b34800d27920b0c038806d2706012401280110052251c4bc831328d2012c46c89c305c649149e88a62805300349e482c3009200a448b896b0cce16343fa874a805300349e4849f00e201b49c183a900920154340946911b249140148937062655241738f9d1fde08ac8984029809251a446a92630efe16344518891124d0046024806d004a01cc277846f001a51449e482c300e24e0c1d4838306721d5ca0e81dd0052053c00882e30d62054c86081491ff1054e0298f088293016402b805502923e647e282e112e90526048811103321f1c3e487af0f4e1e6c24e95612d223d040e48e9a8023015c02980550022403402590b71fae0244500956080531d5c02980550fbe085a006c0490eae0094013800d02f60524014815309c601ac0d681a1065a0ea42d69137299a1ac4945406b93d201ac2c6954713b105260bd800d0292260c0d6898d0b1a162c4cd91d3130d0526c3f800d02f6054c44880490eae0094037802700a60154038825b029206b40d0954b0b5a0fcc0f0894714aa243c1258ef283c31bcc9c888c3234616349558a12829305ec024875713d2273c93d814913b1054e0a981ad13d216444e5417bb0fe01240c791bb00b2251c45692f711ba4a3c320400d83c206840d1800d031e0124c3f817b13b246ec522417b82f627a443f8889134d05ee9d18d3d02f621cc51985a1070907860f0800d031e01243ab806f00da015c038807304da3f0c482860912164a3c46a887f24ee243c2b983ab08a2475447d426d831e01240d688f7237661fc48741e180de01b40ee823103ba01243ab805300aa07840d683bd2f4907860ee800d00de01b403880731f8601c403681dd00aa01bc02980731f1a1cfc0248757004a16b42578dd712fd00360298055001a3dc40f0800d80de01b4006915103e208c2006c00d00921d5c1368905035a0ef48a8426d801a063c024817b0fe62402006c18f0092016402a81a30342003403589d90a9e05ec4ea400d8346063c136800c870b629c1c2426da5ee2374024802504da4a3c52082e3231509b697b88dd103621cc936400d8092009402b805300aa0e8c13683e707f642cc7e88f25209e05a400686b721ad0fee1f380252f5e4eac7bf805900ae014c02a90b31fa23c948b9904f20ee05a4072803d046a0034b0690d70d6a46221f3c0490dfa0c9c1c6863b283109b60bd87f304d90e8e4568936870b4e8c50f426da74628ca024c26d00920e1452583a3141e1dcc26d8a6c874722441d1438587460e149d443a3804a09b41c2804900da01cc277877314da50245118a4b129e199c3f991ef146d0e16136894f074601b40128073009209b43b98a6d070a13bc26a806f00e2199c4628227122262143ef43a3804a0124136877314da0e142c68a4b02931fcc0a4438589aa01bc036807100e622445078591070a21ec2de82271222166c2d087c514950e164488a0f0b221dfc3f742e380b2015c358980e84db1dc40244269a12e0d9c8734149804a01b403984ef017b62144ca404980920e8a05dc787274d012602c80530092221c9c782e3004a1354271853d30fa014c0088055140e28cc5228153121e4e9c7e992af03c64b92024c2e30d1a) (ReplayFast.packedGroup 6 0x39ac1758b2d09da612420a860311162f4c2e4932c894f17141f1d2c50d0e1dc438285a32d76167439c920118da164c6098c7518c613cc38183e3274e1e1c4b4886f02ae216469f43e398c611546368c130e061a0c2798c5930e600840ab82e50806225c97d885d0dfe129c29485b7208505563828771210e0ee496283e318c611542b685a907e631ec3828771210e1a1c39d80cd18b261cc60985f102ae1c0434a98490d7e180c311862509aa13b44a285570bd615941fb863102aa42ac7b246958be2304c18d831d05d62cb42b2845d0d2a180c311888b0c622f4a34ac6b90e5a3c748f084710aa517c6309974f0ebe48e49aa43e38b8a03341f18c588677187451440cd8ee20332111c5052fca00320a1c5192ace147a066c6950e0a4ec4b5d833b271e16641f980cd15462ae455d8abd274e162c381873509e621bc4398925119a2a44a0b97af158103361f9869527620cec2cc938f0e0a1da4b5d873b0e9e302c6338c690b16089c6fb80cd02861dbc63682230be11dbe63382270b16274c4e89883273e609c465882310f6137c26e8d5d0b76521c009934c819b4e3c38296bb0d2a1cec2378df71f1636cc07f8081019a041c8c88d808be31cec4bb85f112fd1d3e19d938f0d2a1c149d896bb0e9e1dbc2b585690a4a1114360872731be12dcb308fc08edf1c1439d8df7117a1c944b886232b6a36f40c493d68e9f0cec9c787050d2a1dbc39289710c460dfc3a7476f86764e3c3b6c7050d2a1d662b585690e9f149422286c10e4e1846274856e888b105427480cd1af648bc77243f98c6202142b9433b86760fe40ab86950e0a1da4b5d93b10e7611bc22285a88be3048cc4944458c22158c003c0071ec90fe634a93b10e0a1da4b5d873b0bce0fe42d484fd257623442b18f650be2154c7b7923d069e580a1fcc3f90d2a4b0462e8445310e31b2222c7052d761a54960875915710fe6290869527621c14b5d873b0b521db43a78df707f2318c22285911fa50fe626b878707f21c9c3928dd101621dba3a7c76d0a421a549d885e70ee6135c201874f002a0ebc88e47738e0a5aec6318ab70cca16443be474f8a42179c96584030c0645b420f843d18d50fe629085e71bee0fe43a7476d8a421a549d887052d76621c2d4474f9f9a45b42018445956e052c60443dbae4e51045128518868f212c460433b89fe1cec237870506761db41a397af0e9e4eac0e283db1fed0cee38288bf08de11149628595318a622c39d8c6318da1d6c3b8878712961c9c3b9837f06960d3c292833b10561dba3c3c6030c264b2c0ab47738e4e1c940c693c71b0a6114360476f827e13fc6b187270d82382cb65856e888b1994c6284ff31161cec2c884450ede1dcc55b8705044e1df46fb8401181259a40a5875b10563e123becbcb0e962324404948918111dce26b85910cca1d2c77388cb0ab2210c71293f68edf622cc628445157231743acc4d70b22199411388c48dbb028c8ee45098b1a1422319c1530a61164e2c9863317121b743198b8930fe2e443b988c323464abc3b78b930b1a475c3ac47738ee62e34aab879d17091dce3198b890b26620c36e4759a51e4b3c5c346ddafba2e2a319c6dd0ee62e4431988c30eb22e2c3be8af48eb316343c346338dba1dcc5c8876f17261bec2c992af23464e1c3ac8b870c665fbc5c5858d11511b7657a876f172661f45c8877d171620ec36e8b852b062e1a3bec76f17261bec2c998852fde2e14b9a85912329164ec3f8593170e1dbc5c98b91255623543bf879d170a2e44aab87ed1719164e3b78b930b262e243be987f17224afc46a877f0f3a34dc5c2477d950a164c5c4877d0ede2e4c37d875d11b61f3c46a877f0f5e61fc5c847af844e1e745c291dd031e47245ba479d8b221e1e4518af48efb1dbc2d58593950a1df42c98b8b0ede0efc27e856330fe2e4c1138b91282216345c28519206e0724bd4477d8ede0efc71187090ede2e4c27e85631eca247c59489b107ee354c647904b02ad1de63b8938e8177162c05d476f8ede2e1c96285a50b891dbe3b78b8b0eb64b141f98b8d2fb22e4432f86f10772168cac28b888edf622c2e2475589e64a4a3a8c68f25511d1604481d08233046409181d08e8312b432d417d82fa552a366c3a905151a36196814f313d19c699a861f31bd19b636586c52ac514ee327864701fa33e20aec18102b90036006853a88fb003423e4473801a11ca064c00d0191190600690108c77003472940b1801a02c231bc00d19ed18c600693c2897f003425f461f801a250230cc00d26b9185e00686188acb00342b24609801a33fa303c00d0c3d177e006932a8b0f00342c3450d801a14322e5c00d2fe917260068bee8b3700348934573801a34ca2b7c00d1cc5000600680008aaf00345244527801a3732292c00d25a5136e006933c89b3003444c44cb801a418a252c00d1ee50b7e00682de89470034710448b801a177a244c00d1acd120e00685ca88eb003448c4041801a0102056c00d015901d60068074808f00340234453801a380a20ac00d1a6110060068d2e87f7003469643f3801a2caa1f3c00d1a4d0f5e0068d24836300340d843ab801a347a1d1c00d1a350e160068d16867b00346894305801a343a171c00d2c3d0b86006967c85170034685426d801a342211ac00d1a0d07860068d0282f7)))) (q (q (ReplayFast.packedGroup 6 0xa740ba403f807a362c7aa403d80d21eb40348145224a041c0c1965703f23eb4088803f01d600f488a40eb828a449409981f91f5a14548969611226e017e877911c807b01a40e48ea9011e00e4899803f03f23eb40888145224a041c0998183009a11ec02f8799226e061c896844700a61f7c01e8289134a0534075878c830f0514892806903923aa4899847b020e04cc0c181f91f5a01340b69611085e447421d84b300a61f7c8e5405f88f60514892813300d207e47d6963d2d22017c0768f0b029a430c0c3912d226e58440fe802f2239061e0a2912500d207e47d6844701620a84134403f828a449403487b90f2e00fc89684470a2a445489981c91d52023c140963c807f07e47d6816d030e3c2c11a9115085e1f044348145224a00fc21d967b223900fe0fc8fad02da061c7858235222a10bc01f87bd00d20514892810703060134029828d051248fa146c06908120a063ef9136846b051489280691c2e11043e49136830f01a40c380e30811061e04881f91f5a05b43de87a70f7204440348145224a041c0c1804d2bee0b740c390c3046a44e4a47906b054e014c220843b222a447401f83cf09a2512c3bb85e7212e08cc140418783f23eb40b687a700d2051489281070306558484b8b5d227210dc14d82db0811051609987f31ff605140708069020a012c07c8f0b01fe3aa401c8187225a10cc146849f0102128488e8419006a07e47d681e500fe0f44afb956105ba09fc84b43d180d2051407f8ea902661fcc7fd80e1020a012c07c8f0b0072061c8968433051a127c250911d27de445492d92710f450a360fc8fad03ca0444b1387a50f765bc4b08829b051a447489c922f212d061e3f98ffb00d2051407c80ff24b63aa478584d5026607e47d68515222a36bca98849f09421e7c88e83cd2c95051689b9133028a3c2c07487f31ff6024424381f91f5a145488a83d1030e3aa4b1e94d31aa10f4603481451e161fcc7fd81f91f5a15b41e8962908110f460348487028a3c2c099849f094216a42d3911d03fe0f420a2c48703f23eb43f98ffb022213540998069226644dc0fe81c90a2a3aa488a84951b5e023c077842d2ce620743ca87970f8605140cd856d0ea62b220a2c06903923aa401c818303f23eb402681450f1244441448d4d13ce014c025844b21c9121e26a914e826701a40de913703f23eb47fd81110a6a1fbc88a852100d2060c247911d03923aa4047813303ba121a099d133225a07e47d681330f72453c3cb843b0fbe58f2247cffb03f214d43f79115079e3eb4088912d0a4201a40e491331d52123c23d81332bae185229ac7ef222a01a42b09133226e14d488e81bd03923fec754808f08f61f7c3bd963c8fdf145489b81871d5244b429080690fde453c3d6844103f23eb40b68e17022204cc3dc8797101e47648998f0b1c0e60ca407c0690feb07fc88847f3837a01a23f7c069091e1eb60de8ffa891f0774034818303f23eb4243c1e52cca3c2a212c1bf1ff5061e0e48069a26e40c4302912d0a2a445489985b5224a01a42188425227226a488e40698c0a44b40c3848f206244cc2da91250206111c02982890a2a445401f913701ca07e47d68169009a1e3403487a5103e121c237968d07c244741e69634890f18148969031226616d48928447226e039424781f91f5a53040e195b91e1646847fd40eb81d64472072c0f301ca449478584b7090d123e8189133091e16cc896448fa26644dc81881f91c2e145428891150b6a4494223848f03ba47648d3448fa06244cc2da91251d5211ec0eb8e172dca3c2c7c1969105ba1e64418968d223a14d400a94f522220e6470740eb83f23eb428a9115086244e4917872304d1025607580951d51121e70b80f101d603948618ea91e165304aee8487091e0bb20fcc1f9226d10260e48ea883f310240fc89590812453c0fc817c881340c43d6840922591eb6888821112b10a561e1804a851f439c14a828f20d51dee3cc88312d19181681884098b6644ca0b2d1152b5e013489c91150a4605b421593af02ca430c21580390812097c2f385e90c0a127c84b94872bf2038c7854165885600e4076829b290d00f60b2816b02ce014c8738f55055200f204ac0e51e1653040728f0b012a03c486180f3224a038470b8487091e0bb406d849d896e44da0bad03121ce05d401d87890f5a1dec3db81811f5a043424e8fad2062439c0ba937106e644440a68d15234d0a3e873828f053a425c6ec91388fbf385c07780e3224a3c2c3e4c1fd23b11f1eb4b95c2807b41ac1519097056244e40438089009600f414481bd03923fec7548a5901da654c3cc87d32dda44543e38fad0a2a352489647c78226358488847c5886a10cc89c80ad22591ebe08d82012795052615381488f3b00d46724787853603c43d44775891a110408180c31d311346b0884d10ee91df602a86ee8eeb148c20442a1854205223b9c7750f5604b23b7c2f12da91da64aa92ba8e9f3e1c10583ea8e0335d41de40118b22004436293ec8b2f4f9c91e92648aa71414abf85530b2e255234ac4e30d1219bc9f58e26836706840d946839542092c5414019803257ba2f8c503066a1bba2f5c6fd2729159622d89f4894f32cc653947119890f8e98296da82ab0f8c1f98c7b0e0a1dc484386870e76129c0668c5930e6304c0aa8c7508be) (q (ReplayFast.packedGroup 6 0x363406e44258f3a5bba1f2c73f07ae0b2401b431f8ee225c20bdc17b04bb0dfc09c942e82f705ec1be985e82f70cb439f8f65084a05ec08486b700a615cc220813f278905ee0bd92c5084a0974aa5800084bb0cb4c31817b30be155c1ab831f00a6105422084e711260974c6f989e863f041c08181a103a1097639f860904ba00d4016823908da375a0bdc32d0e7e0f94029844109ce224c225817b0dde1c142d79729073e0c7c163843f11350f96212832d0e7e041c274844b02f60f94377444b8b4e514c3ad443f865a1cfc37787191ba61c14c6f839f0b5d1096196873f088e109409f835d06c2063405882a900a6006c274871b0e461c8437798df12ba48d41d28a5306120f049d8857b0a62514a218c65905920b1c16f4425888e0cb40d0813f084a040c11781d0884f0ab46a344258ade0d72153c2a72945105e084956e8813105436040c38882030a202c6db1eca0f96382800087c3168448f43d18e764b14382872912aa22f41e8938f0b2d0f4696285a90cde1a1c3b8870507ca22f471384e507f1016e0d58705117e1a1c337815300b50c2e1c788be858b0b146cc8d8306150f3e31f8f06879b062449f43ad9fa242cc1b390fa871b1bbc288872a86a319bc221844b2701069ec809903194501260248f970b6a00f2014c0292071016e0d381ad30f6016a17ed20b1c724dd42f242e3903a32246518c211736298464f42db9eca0d4448942a58572064c90189f7071a21cc36588cd28ad0a3e37d84f327f6230c3a586270c5a4f6a146c40312360b92140c58d0bba510a134c0450676097e11c96f4846b117c303856b2769088e1d780148437041caa6847481bb03743448cf8841340a4a00874a83f3199422883ac83e70d1c17241df8e7a154a0c3c6fd2fad05d639e822282cb1b9c293414d8662136a072c4c701c901ee052807a818712340614145806a1d42095c29f200d03ce22e955081df1cfc2f840eba8e24a3415284170ac61a3c26982ff04fe1c3c921807d2c1103a6994843e81cb03ec6d640e3901a18749b240ad8ad215ac029409b833a067c01b40979e2a1b840568726812b167c39d87710ed250fa034c2f123f1019e25c82fd0a7635a201fc6db0dca154201ed09d1f660d9c875401580d2005404a9030802b01a4070805f225a07e47d6803f226e148c88e80151e160824b3f8096802b017c89681f91f5a00fc291911d226e1484034806300c200f47aa816701d2039c89290c3002a1ad42f380670f6644e201fc06903f23eb401f809b1e16038c0f284251d51026e034809b2d4e06fc75480ef093a449204dc03f03ba017c89b809725d612dc8a74097807a076201fc1f9007e3eb2034c05f229e44dc02f912d0c0a026c072911d0876017c89681f91f5a00f47aa810d02ce013470b810709de11bc03485210ab64fbc20c8015244a44541e68685239637ec1f08053103e06243da90e702560a7419c8a670ce644e2034c0e5223a10ec04d810709de11bc04b8f0b03f23eb401e8f55021a059c6c5812903ca1ec47fd879b2d2201a2072c05f225a07e47d68523085200f46e58f548137025c0fc805f225a3eb4072911d0a46127c785803d1eaa03ac20291a7020e04340b3804d0f1e026c88a881104bd03ae02f912d08524474072c4b3226d025e04b913681371104072409780be025c88e809b229d0396144828f0312014a04dc05f225a07e47d685231c2e5b9425b8ffb013607f497591d91d5211042248164813700f47aa81f91f5a0394818409780be00f47aa81f91f5a025c04d903126ee5b947fd80e583be362a04dce1703fa026c21d91d88137017c8a740978986017c89681f91f5a00f47aa810d02ce1484afd911502521ec43cd8833012e44949bb967f03fa5f7c754808b2ce5025e07e843b2d02025c2774069837e3aa202fd13700be44940fc8fad007a3d54086816701ca026c03489c5037e3c2c75491612265026e072805f224a15640fc8fad007a3d547fd80eb2062077c04d8d8b21461eac38185b50f421f0c0798f0b028a57b40e8414584264442079c1df01e622dc6a88e1f296903ae7fd80e500be44940c580eb0fea07e47d6803d1eaa04340b381290f561f0c3d08d8b0a423fec0ec95ed1e1603a4a5a8d51093e598a075c1f91f5a00f47aa810d02ce01340ee81e51e164444af68e331a9a279c75484c30096439c077911d0532644a072c2dd01d60392099c123037503ae03480eb03f23eb401e8f55021a059cb3c8f0b026607740f98ffb29e257da099c03d1eaa07e47d682f529c6012c07f83151cb63aa2075c05f224a03cc075903081cb01a4075805f03f23eb401e8f55021a059c02680e50f1d03ae02f912501c203a4a7181fd1e1503962b485630316449421387c5086a10b488e9139222a086c9f791b71bbe1c8c30d8d450be60c24171951b232101a67f3805f80be00f40ea954d222207fc89b405f80d2017c29081f91f5a00f47aa96591b1501a602f8521007a3d540fc8fad1b1607e48d396e5226d017e89b805f020e416202fc1f91f5a00f47aa903100d202c4025872322721e1c218805e80d300f47aa96e503f2469c7d690a3088e439c9b880e506ce042489c909700d23cf2072c6b526e101a6873903101ca00f47aa81f91f5a013414e806902ea017e88a842b00bd01a6873803d1eaa07e47d6804d0862) (ReplayFast.packedGroup 6 0x3c148479023220a12845cf41219b0e0cec05b83f52b1e396208ec77107761c848848099220e64c4044902a822f026438f9179326202243b8873d0e4204741dd8116823b196432382eb022f441c8159108813302640d184ff3262361404c9379311213ba04cc72101321dc46e8800081331aac39e869f0922196cc9887710ada1c54390852118a2077c1208505095202644918117073a54f44784117866e0ef47829109022e048408e8f2d1fea60cc7d34505a4d24a6c46381b0895337441208d850a0a12a4277839d237114161208505285212a619b811702420742248d93108ca117c6c284ee8717169c59b428181fa006c2b9423f83ee08fc489958083c7227c9de8b5a817f61fc24840118022078c05f4011b0fe00442548b1f0b22163458997b7163102fec3f8b15071600442548b1f017e2bcc113828116325edc9668b12850361fc1c5801109521c3458f82810f7e2c4205fcb15002212a405f86330b2a0b740ee8227311e526c7868e2f1e4d18ce58a80bf05ba0774792949b25b50e2e00884a90aaa29c20f1c0110ef212a2008d87f163e18cc590877b1622078c58b838b1632466458a92ab11aa1dfca0b836f13322c0c2829439027e1564a9f8011162518cec3f877b16222c7c590878d13322c0c0f18b1707162c64282873d0b2246645898c85275a50e40d586328f1b078c58b838b2fba2c623bdc1e3162e0e2c58c85050ef623543bf878d28522c4a3c6d87f03c62c5c1c58b190a0a2c7c9d086f30e1235d4581477b83c62c5c1c58b1916424a3c58e89e525562c521c5d87f16422c7c2c681e3162e0e2c58a92ef163a4a3c46a92630efe2c4ca0b847baaae0dba1c5d87f163e364493f90292aae2c4a0f1d87f16422c7c0f18b190b1a46b4378836f2aae504458941e396420e2cc3f8521163e078c2329669031e06b48dd8b10871761fc5908b1f0b222c4caab954123ba11ec588818f071512a63bd8b190952631458a477b962e1e34589877b09522c523c6d87f163e4e5c378878987e60dba3bdc73b098f19bc22d84e30ee21d6c678855b06fd12a6c3f8687162e2c7c3828771258a0fcc814847b0de2561458c988b14e212a41138b1300422c7420180210cde234c649904283c72c540f18b21311629c42548b13091f123c8ee44a9b0fe2c7c1f9822721fe11ea0f1cb17162a1d5c263867f270e29c42d788d92812212458983db15fa12a40f18fd0898f068c26385851629131ec3f8b1f0cfe4e1c46c88db108621243c184ff310a2c4c2c886652d6655dc25491f107fe131a3bbc13f00aa14723b4c68b082a149435d4223b0fe088a3a9c227312909de345852504ed1d4676c87dc8e33419c85e82cf1d451c3ec3f8aef0296313236dc81d16622bdc59c8b1314c22cf236cd46911122de21bfc66f0d120dfa172d87f177231341728cd48ce733045d4826f187118fe02a800c8a6b1c242b183f886ff389c2728694827b0dfc2b5813d0c0a1cb47388da889030ae424080c10dae52b2263c08d0a690dee9d388710cd2055c1bd84c68c5b308c30ac5c10c29186e8e8875c85830b0402a4129821e31cc09446158e06182637a86d8860714cc243406780ce0c0a25fc219097e0852303d02721be0f0c85e460586963c521aec6e10e360d720c0c1811b4517e695d88d105623412008c4d70cfe00420bac59502e917ce2ac85b107d607ec8a34527844e149a2f8cc1f28e2305a2f3c37120a915ee1b9955a8aa7154c2e645618b8e17e212fc04504be595229ac3dd0f3e4be2081c07d020614d22adc68b1cd5154eac795691ca9154612591b32ece0b4a29dd89f078105460cf80cf819e054229ad4832e4e074a298d31f0eb9149e19384f3032651b43e691c889b7085c8f48d7889a302b428c44498892041c02944c7819a164a0bac70d2e3a05d21fed75907f912e60e29508893b399475c419b811e066a246c1c5000101ee34b807a890f11ecc3f8c4488f711ec24384b90aaa30ca243c47b093a121c6078aad06cb064c2c68364890f2ab42438c3b08f616343b88a3f0919121e25c8c332a8230742c893b71186468c2439319188d121e25c8c33251e4aac24344b9b0fe311425c847b88f6311a25cc4b9093b127461d44b9b0fe31141b790290b1a20ec8f788a3183a30a4461866f0a7a4abc556936324c2303c2b28b7e893b61fc62284ff311663145568c29044e4b3460e91db091f016ca04448d96fe49841b7448798862794614447b890e303c23d848d187606b477e448d8b1a030446a877f11460dba23dcc2908f630ec8148d9088f730a42438c0f0eae06b423d841d183a6214642448786de121c60e8591121a228a243c487310a01e461d44878eae2ab449e8c3b090e32140c791ba890f2ab449e8c3b233230cc37d875d11aa46f43bf8e1d06dd11ee3798bc308bb551c27f813f2cd215a47f240078e1a1cec962875b0ee2158c9ac8006873f1a64352865a86c305ec1b086c11f1205ec1b0839f0d7e19bc5e8813f02850e7e0bd8361065a4cd41d292350342294a1b0c13f073e0cb49e083612042076a1cfc32d06c20e7c1d282c3204207421cfc32d06c205ec1cf92350c9e26ec93a439f873e50d4196845d06b911b638d86ee873f0cb41ae839f08bb06341b0817b0352076c810974706a214921cfc39b065a05ec5a5839f245910fe39f936d01fa))) (q (ReplayFast.packedGroup 6 0x179438385630ad23974b25813f1ed917f6342866b23c61784aaa974b30191556342974b148617f49f79118883f188462987710aaa001c382873b117e324420f87271176005220fd8c5189e1dc4003881d0aaa2ad43118613083e055c2018fc70296301a310c555156a089c3a2858d0ee20fcc62a9417119a233c3c1882925d215644b8861b86e20f222aac5553116314a2aac7450aaa2074279853d189e163496c8873119a0fcca0b8c548acb1cac036872484ab188412a85e08a770fb41364483890631dc62087b916b2199cbbe931d0de24bdc66488cf2aae069c3a5448389062fec1d4817b0aca2ec41968b5906261ee4333853b0cb20ad441c87ed0e96332495981a68acb120c5fd83a905865e0ca4893c90c363264337856515ca120c5fd882b0b5a089c817461b8f7219942418bfb05864f240d281a907520cb400a9861027e399c39091eb281e09143ce83dd006e095c7c88cc889072d6430d88c90ffe120c5ac461ba3861ee2241cc410f721bcc1918373299217d412293f088630c8cbbb438b9fa250cc8c14097812e0b8c24184310a2a03fc083871d01f2041403f81cb027e5b848f192c504c60e2a241c2e3012e1dc411781bd1fb910c60de964682931c3c3ef40a7a01a3f5c0f28f28812f025c0e581c90a2204fc09a856905c6029c28a88930e3a1c4c70085cd1cb1029e28a88930e3a1c840a482a10a2a060c0af80a685c7072c00a40a7a6a64d3c2434097839604fc24180a70392538c0f881fb03fe077428a983f11261d7c05682ad063604d41dd8097093e192a04bc311044210f421883a5012e1adc24a8eb3103a0b8c36d8653080e625430d8b9c8907538c0ff92c4814f538c0ff92c529c607240f881fb03fe029c1f3813f026a14540ee849f11e63d7c00a86ab0e261c8424148f399d2383470296851a19120e3128689071a23cc2418fd491e70e5c7ea464b9d4e44bc88996851e11029ea718183039207c40fd85150a2204fc09a88f70c96193c32695030d0a029cc22843d08120b7c38987212a46224c2b480ad0b9a23ca47bc1830a2a538c0ff81f1039204d409f851103f623dc22396012c7202b402b82772a460eea47bc4090e26224c20a86bd0c86173459b42a58b1a0a9247ac06b110d0b963ef82e50f8910163708713080923ce7b686ef07ea56b428b871d05650106337813f233e0104373814d01661a7c05281d891df1cfc0d08181042d23ae106815a91d3102420a93c70e59239e394861f0e49239673686308a7714eca30461189ce1842135c26b1ff101b603687212a8d15e62bc840091c700443df8587095229842bf42e3b0fe0b8a0aad87f02a92386c3f8a4c91bf61fc7d448d3b0fe33b2463d87f2149069ec3f81a6917761fc8ae4847b0fe211a262d87f098922e6c3f8ac8916f61fcca148b1b0fe611a457d87f3021229ec3f9346913f61fc976489db0fe4d4244dd87f1c512266c3f8cd2912f61fc6244891b0fe304a443d87f187d21fec3f8c3690fb61fc5d74877b0fe2eda437d87f16e121a6c3f8ade90c761fc5d3485db0fe318a42dd87f15b1214ec3f8bea909f61fc546484db0fe2ac2425d87f18d920fec3f8bd2907b61fc5714833b0fe31d2418d87f196d20b6c3f8cca903f61fc5774815b0fe2e02409d87f18592046c3f8c4c901f61fc560480db0fe2bb23fad87f17411fcec3f8bb88fdf61fc65f47dfb0fe330a3e6d87f19051f26c3f8cd48f8b61fc65847c1b0fe328a3dfd87f16c91ef6c3f89428f7761fc65447b9b0fe33321d7d87f075d1ed6c3f8bc48f6761fc60247adb0fe2a7a3d3d87f17e11e96c3f8bf88f4761fc586479fb0fe30023cbd87f19111e56c3f8b9a8f1f61fc566478db0fe325a3bdd87f18411de6c3f8be08e8b61fc62c470db0fe327a319d87f1675172ec3f8afe8b1361fc5ab4587b0fe2d3a2bfd87f1689142ec3f8a808a0b61fc59644a9b0fe2d82250d87f198d1246c3f8ae8883761fc5d94337b0fe326a183d87f17f90b2ec3f8c7a852f61fc66742079b0a64c427741b981da4c9a036d87f00da06e41d741df927e598412141b98e2a048e45f80ef02430ccc320411d80e262dc2c383a708d211ac08cc335006d02de29282ca8133442c88385b1221101b63b88721016e0264c988d85278e1a841568e15011205fc036846908ca15f42bf8f510001026605b81ad0e3e02648bc80b7074a0cd4a918640822f07fc90740b781321cf438a871f022e02dc0918121023a1cf4c988089023104866c2873d023a1a843568d87149d04769189668816f045c6c2811d1bd6048401680b703be048408e868b022e64c43b8873d0e4206e49e386ad0112081c0bf865b1b1215f42bf8001300e492a0dcc68b01320ceca9383072b1e0a8c6e181b8840f64c46c285cb0e89077e08e99311b0a02643b8873d0e2a1c841de92b5040e1ab404482eb307e1d7c9b581df0001081e3b883bd0242045c08e868b01321c7c918833b2b1e06e43768863040e084c2c441b98ee21c543908d8f048659840c4800082431c5419b88be823b045cc9880990ee21cf438a87210e3e0eec883910f221210cc08e90bd01ea0a6c09083371ba6363c2858e131f4e01340b681b91b0e0cec1fa8fe9052e440a0dcc6890d0a50c4988908f220a17a40dc8abe8243443c88399311b0a00d401681210d121a1406d943d0836) (q (ReplayFast.packedGroup 6 0xfcc2484027891e21a4216850b107a009c09f97a7075247ac3c7884f2aaa14343af880c891f0f44216c42d0e0a4c643b898c5147e21a418c884d109e13fc45f8d7526fa1eb43af92f5101910b624784f7085a21a42ca94352c8e06f40e28a0a885b13dc3c78771318a0c6421688bd101913dec6283190f1e113c27f870507e622fc24883210cc2142c18c880f0e6e1cec15c838710325d94310880c885b4b2c30187050ac90c66216873f06323d94199870901de216c3208ad307a2163411d8ada863310b418c830b8e0a1d6c3b892c5002a0c2ca29431990b62b4427b8adb0d860c6456944f7885a1cfc42d86c50de21bcc56a8a95065a29dc7b283f32aae18748f18adb158a4fbc2c885e515ae19e48ca442d885a2b6c55b8aa710b60fcc56a86f12efa29da270c3730ca610c2216cab710b601e456991bb031e47745628837154d0c663ab885b15a216bc37d94090eba2b1446a86650fc10a669778aae8477183c93e41799e5240340f28daa80271fb41b74003898e089c00980030791004e14c882310421dfc8d191c08007131c14c823b06de1fb446588c3119e35748d187cb1052004c95592bf07962224a34842d02f210bc2af886710be1fe43db831901ce07a400181ea885f10dc2178db6885b1fb4466878310ca16fc07a83190ff621542708ddb085a36da11dc4f7012a08ec29dc61d0ac908ee27b85bd012a1cf46a785790ac601144498583047614ea2dec4ff012913de36f8299098e02542bc84f70e1200442c1818f22de46ec59244f7812a15e40d6870912f50a6627b84c7012a15e411382990b7a0054384871308e516f60e081c52a121c4ca12903a8533591c14c8fdc89ef131c04a8579117e0c8411385bd0ab2158c4328b3d28124774aa085af031e2cbc271939b205213da432c6650b223b6a2dec0950aca180c30e836f1b6e0f749fb4299a37254f45a392cd1679025604a84c7044e23cc2c683650c1e21ec46a92e901822cbc4a4894d0b1a183c43d85bd0866142441483c907960dc414c817901ea618491f8b0f10ca51342af88c3107613cc95792d90ec123ce04a848311e623543bf87ed06de555c59a8e9091e74aac94792bf16822d549778b48912b233c46e91c08f131cec96287710eb619bc87b855a812b0254307887b0f11142643a88cf0a111e2626380950b1a4ba42ac8227012a16341f9831f20520dc4bd9874a8ee704ec28c462b8ee65132263c89514ea1e2453c84c70fda0dbc94594073102180c53f8a77143a37fc47944c7912a29d43c4862b15061cec46192af11e6131c53b48f38f1229e43158a83012a1634c2d48958f1229e43158a83107602523c4c62b150602542b683d1800e1dc42b183d08c5718ac53a866511e6225453d927f0b1e29dc3a58789118655c453f462b8c5629dcc4088f28f135f1c3c448f386de1fb446191a311120042315c7570c5649ec53d4789912a29ec3c48a78912b1d5c31547898b1a0a3a315ca83002218ac5378a3114e61bcc37e954114ea19942c8945a8c572a0c31580108ecb06b4a31462b8d9a29cc4f6883706de08d453a44f58cfe55da04ac09509ea15e6962862b0af2088c3b1875a8af31d6c3c487630eca00542bc81c12cd11e262cc8595002218ac39d875b0ec61d9400a8df70f1229e453b84ff117e551c70586270c42180c53a92cb14fd1e263b287630b3216541138f8b02962cfc966881d0c4e22fa3b9d2a5319518ae0d6870505160c2c08e44f7a08e0dba27ad88b01290646047914a812b02540088b0906e61bcc0c888cf10524d3453d8771284e088a0c8c3f3272102560088895164e02543b887052d762becb8b8788812b004453d8705112a2c9c1938339126224d439d813f258a1dc41f9809520520dbc6488b490de2052c31593e92e2a3cbc27b84f503220af43b9489587521e763b880148e8b164426245f98bf2244a048c091025111863948d851b6501be39f8f650ac6244c2fc806f01661182139c2cf04e518de8d294688acf021403e85670c6d1c3e92688a28c2f1c1c30b87268d1f2354a10924d238116ce40d87cf10e6205c42c94472b9616cc8e446539b3a0f2415e82290031192e1fb85e92d461fba307d2770efe14222fec60f0bf90cf6198832f067a0f4c2514627a3ba06ac0a945ffa66a4a7467345e18b22163460d454187520d82286c6690a810d1e1a3925489b31bcc3788bce884b0ec439f8470883f068caa396472cd21c4c2bc426d877a409a09bcc07083e316c3a2813718aa0966b8687ec826f107c62d8745026e2f243798045048a53243fe87ff2346232412c41378e8a109459181370d1e5cec13285ff0826107c62d86fd0f02164c13e866b1112235493b877f0a1209b2212c41f18b6055c33c8b23251e236492293d10b26107c62d87450dfa04dc33580451126095c1f68cab04db314c232826d0a1909663a38627252d04de20f8c5b189e09640ab8745084a315433f85e1027e2c8c3338d9118a613fcaa3855924a2244c022881d04ae100c136922709b2050419881368bc3107c62d825902ae1d1494788d50efe2f248e18b22884b1d1432f841f18b6313c37e86f111290966627825917921d14379841f18b61bf444a86671645096620f8c5b189e19fc3a2929711aa1dfc3f68c550cd6183c6b285e104ae09642f2813f084a0fc448984188c43) (ReplayFast.packedGroup 6 0x1f407d908108e2013c7f58301001242240ad803102263d040d9827320b506ce725825a830f013c85690190602083402890a701ae00aca9285b7216105e6180804f02f2427c08d81870602514424e418781f65da20bcc0f903ea035c0bbc02b2859051e1c98d6a8237051c180820102360f140bb952507d505de1808201078a013c02890a70f5e1dbc4b64147860208041e2804f00a212d48ff90a705e20bfc3d78eb881ef03dcc184117830e05e41d8875b02ee169c8a883b10eb6045c0bb813102f206cc0a381a682ef5e0c2b181a12e560b0c1d881b3316e5d440bb86e10dda06e42058df083731a2c2a685e520160c3a0dbc8990f7e092c3d941af8ef2162c3d241998b4e44020c3d75103425cac1d898b7058606bc39f8186822f5d440d0972b076262dc16181af0e7e045c0c3c3d724ba1aa4356831b20ad045e04981792f065d440d981a12e560ec4c5b817706420b0c0db81170de206645f28bc1030e2c220ccc6f103321fb40088c2711962324461824b1aba1ffc8d1972106864e1c301837120aa30c208bc487022e2fd20dbc1b7090e06e408bc88906e6045a0dccbdd24fe2f9a0dbc259002206dc5de927f177506de3f688c90ffe232c6ae86f10a6617d4301927b06e2305c9cb9055184906661b98b330fda0c4446492c310122c2a049d7832ea206cc0d0972b076262dc0bb902902f2024c461874b27221bcc3a2409382f25e0cba881b303425cac1d898b702ee1b8419082c3035e1cfc95780932c320f5c92e8915090606dc354904128e206e2049d2af2f065d440d981a12e560ec4c5b817702f21b840498199036f1cc424184f3262e2cf45f1862d1939024e0bc97832ea206cc0d0972b076262dc0bb832105860e0c0db8483037209340498011178e08dc62340938642120c0dc8805205207740498b0f167a234c5c7907d1b1651fa049c483100a4abc19081dd047e2ffc52d8a57193a1bcc2c792c70e9a4c4c83e88cb11921b3c27d84f91b161fa43ff836d0686099412392c330ce0c44047809305ad08fe241823f17c62fb42c786011196210c2b196b307ba37c2126c37120aa4aec3598613326e4b0a11fc373046f0c840d389fa837320745f98b51187232f42c78e50836f0684b9586e103331dc4b5d417983420ec4c5b81af0c81051ebc1975103660684b9583b1316e05dc19081af0df6051c3da877b090e170437a87930c82221a0bbc6e107621a2c161901517b219ac992933b1b1a05941ea830e828f0684b958321076262dc0d99751058606bc44488d5022e49dc1b98779274e19043d241318fbe051c0988862828f1f7c0a387a7065a21fc37e868105ba238446c924503420ea4a91858731764f443af87ee828f21fc2f58586826321fc0d082c32e565e041d883210f4e0dcc43f8889022f235c46e8809105225941e3826506224b0a072c0e512a504366158c3523de30f2046c6b908825b1a031cfb921463d7200fc1b70239003e0c5808d022e041c223861f0162014c6308289055205dc390871b0ade05e404b83530eb60114338875f1c264b0c00f800f03820ebc1ec811d07063d3c0318f9f1f6e3e547c78e8d1f5e17a4008836f16c612a45aa85d30ba241ca031ce8500c63cc479f8f451e763a1c7ab8f5b0bd20b3c047842b169a00440a381b880c704340b3969b0f561ec43e1879b00c643148368eab32aa3ff2031c88103ba06640318131219241fc2f4860a83333bb46ac8199011e3aba098ce7d01da07f4756400fae5e384c6de910f1e9a3e9c75190bd001e04c4882401f812e07343ba83d91e9a3e9c881934f220a04340b3801e82f3045c390861f11a105deaa6811682d34bfc360405f8e42017a08bc7210e461b0408285690609039e2b7822281570c4c463408d93ce0dc40b487210e36017c046963b117e158c0838081012e08bc0e085a91cba05e429b8318811b1c8402f8563012e08fc0e689e70316045c0bb8381055a0aa40258f291fae3dac80d8ec3011a039c055417786fa02b20b4c16903161c84391840f1a52022463081070d8105a639087230ac6279c0c5816902ee07fca63954b0d8105de1f3816f820e123a0b4c68905c6279c03f82ad022e1aec1ec8878823f009c40f40f1827e0742026c4370f0d001600a8607000a1c8488440058c0e001481390bd001e3a8c01c801501e205dc38f910f053610dc0268719295e173cac7404d853603c401c92070f3210dc0bb81b932a616dc0468ff5220e4434b728f04801f013c026908f1cca3e9a002d0bd204e181c00a80051f4e13dc0b4804d002a03c400783570499003e751871920ce0a4c0074005a04e00547518e0101e2181c1ab82370e3213dc0028f4d02260d3c08f910902ee003c02891050a865fb208fc34f023d0016078833902de001400742378c0e409c00a8357069a08dc27b824c86af0a6c1ab44f78e3e1c84887843722110d5e38f910e846f3804028804f220a423c2a182372b5617dc709424d81e20ce41ab8f4d02de3c6a007c039067206e43c58def001e1f5c7a6824d06ae419a247c10501f2426a246c6592ff111ce28c8583038a11ca216c1bd0919009e216883d091e21a496285a9004e203c42684f7109e16f43c793a710ea4bdc2bc45bd89c61e222bcd31d0a1513de01382dd0b89009e216883d091e21a42798735109a142c01387ad0c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec41581bd28c2392c38f91788047083401382b9004605d4559977d23521bc497b8aeb119e228c2c6859115ca08d45674175804e24a446a81750d8a1d720bac02712522354a0188c323ee5082011c79d0eb6008c0138929108a0e0c1d7813f0e7663140ba84ff063214741ee93ef0ee20fcc2f28705117e382c31386031b6e2b2c57388c115b9008e1c183b907a21a1c39d8027004609d4555977d0de20fcc57042758cde009c15c86670b1a228c46588c31aba4abc8fb931d070e2aa436585dd11520c6422684e331020bac4de84868047009c45c88a3118647dc98e8aab00462aa20d9c02715122a1c41d8a8a823f13fc23940bfa0aa25ea013c0bf09220b8c426811f0dfa0bcc46b87ff1012009c29080fb0f5a0c8c1b986f505e103ee39f80fa804f21341718275017e124408f86fd004e21a41829409107a13cc0d987ad065a0c3c18c97990c690c3e39f8d77136a12ac0f08de525050c16aa085aa84eb1e3c05f849105c62134013811f060a09d40d9c11f0dfa1ccc0d9820c860b1e3c171884d004e047c18282758f5a1d94a31883d031e09d2182c2e3109a1b5c3648027023e0c14384870710d220343aa817710790c161b986d70d9213c439f811f0dfa03bc37783330c8220f4279875d11ae1ffc40482f1a8fe362c1a240bf8a160b8c426866b05e21eb417988d524ee011412b80bf1b1a0b8c013876528c60ea41c2883d031e15c43c740bf823e213437e884f2aaa02fc3c042f39112047a178c50b023e1bf419c83731b9e213c17895a900890bc634582c30cd6047c3af880d0cf2585c1889819087e0cea171c84d101e047c035850a817f1d7c05f42cf87a658cc39542ad8ef60dcc3bc42878f4a0dcc44340eb81d6600a142c0c10d9a03041429427050e03045d8804d1602163445188c3255e199c196873f175222a48f7883b089a2e8c5ce86891aee138c16383a92f1a62ec07b875f236e224ca664287809a0ab40c38286855b1b340604287809a2df457d970d11461fb45d588c682ff138c94198552ead0306060828715e203040bf804d030e2bea0bfc04d034216143798af90022107495586fd06462bdc70d817e850f509c58040c1809a509c0608b7317061bcc8e188c90ffe5324122804502010306026866701822d9c1438b6f0ebe55540228b6d2e1a4e42143d28f252223545b6877f2aae4ee45b440c1809a199c8e188c9118620248d1804d0de64a4402692ab01820a1cbf786d8850f2df447f8bac818316340604101976a092c5b940f1b13e150411785fe809b172c026978d076a1fcc026832d050e06841d4989f02f6548cc5d864f0cb21d7c43b82ad0cb2193c1d4817b065a52ac301917919ce109c70a8105020203c2156c3f701ee22c2026c04d284e1fca026c04d10fa0a1c431886f055a235493b93a70f2a13cc37d87332aae0b3c40a404d850e218c43786fb0342161440a87f5115e1d7419183731ab6585c46c88d71b724bcc3ff880910b217d4c6b841b04ca01143af824510ee22c41a094c9143a01343648528859f06cc20d42ad91122052143c28510de4a7c3f988150a420dcc19186fd1112235c3ff88090bea0dac20d82010fcd0a16384868c84ff470c5b541198666046213bc1a10bbe513a139c163279a50aa133d20f0009097e0f086ee84bb162c2404103820e040a12dc6e10ac10966327825e849b1a2473b41af8e8a06ba123c08704ed08fe2238350846f1b849be416586660592106c4c70a1508161d4825c840307746c540f38a0203ca0f1c0091df106e615b93ce80773a4c7454019807600620d9c5c10c11061e2c6823a82ff1cc446b88d5116a1dfc314874682f3199cbdc86c7235505de0d6897a82b7158caa3411b86e215644b8411387323d9207dc3a9065a13f48cf813f08da1462075d49b03c5037e2c081ba81af1bec43f4069865a0d6a028d7eb287a1c9a027c00f0e4d00a61d781d6801300a40278009060201442388dc105fe388a028c04f001200a46e0804f001200a4034830105fe03ac75c4029809e0c040fa820d00520bc41808eb922b2399438a830102fe014489f8e23221a0d2c06b4029809e0024180820d03ea014489f8e2329da081401440d78a86368a027c0090602035c02781f52935013e02783010226013c80c800901ae47e406f90810056013c18093cb01f5035e027830101ae044e106909e81d705dcbef40d7809e427c027830105e6420407590190226013c075901905e605e48404009809e002406b811b01aa427c179908102b605e60278dc906020f0c133908882b7013c06b80eb2031046e02780d7213e0c0410680090771035e180811b05fe035a08dc11b060207d4028913f207212d48a385b522a1046e028913f0602046cac0949d02c600c471e8eb8823712f425a940b023600c471e95ab01d63ae208dc4bd096a502c180942d2796056c041828505e23ae2004c11b0602002406a80d3058605e417f98b7074e0cd4bfd8037082228120bcc00905861a5c06980d502360c040278051214e12d40bc98b7074e0cd431d97fa82f3002402782f3210203ac80c8301009e044e21280fb87864222075ce4f06010026180817901ae393c00440d7841a03ec06b802d0056119c14380eb02c503ee03f807d04fe00c44754009860205e410695ed0e7e046c0278051214e3a6c25a818700fe) (ReplayFast.packedGroup 6 0x4fc1dc882b1c6a15bc705831d0242076a01dc73b09fe1bbc0178331065e1a1c32380a3006e0fa401d87712f6a5b1a01dc4ff0146191c6ba803b0ee21a1c3b3921b210d00ee27f873b0dde0cbc19884011aea4f8401180df317204fcaa396210e460d8c0e081c70e3a18943ad856b0ab60bac140989d052a404c01d402f867a1b74260401b821a225a00bc0170045002659481df005e008c1168fb51ffe044410f800901ba003c04b90ed1eb2006c8a391590e3a455c21a829d001e43b47da8569214605c49b480f50542431a00dc0971eb2003c7da844700365a6c85187b126d21e6c150829f218e41bc88681cd32aa3ab206ec02f0046087c7da8fff022245448a685f3229a037489f930f2d0103760b696110852148c71b4085875e0762017c1dd002f3c3c0ef801701f24564a718231010a060c01786b30e22187430986990d4a08d437280dd058a5f7c12182330a3d090e2a784bd0a0d08d607c973f1aae037416297df0a2e08ce8db84c9249258da017c0f90462060c042920f29c63d6401780f9241e538caa28516805f3ed48a682cf06f244fa00bc0f922b2538c9b68231241e021435886ab0d3e551488f843f0cb65cfc4a282fb005e127c9b4909f227e005c8ab421d87d6375c2ed420d8d5610fa0ddd205004506d69b68da083670ebc886418d804616ac89040a1814212c4b67418597b6093c60d41738516069a071c7a5094214cc2c440d38d82184c3128bd10e46368499094e3012e0b84ace83d93062038c93c80d3258a16a40d6822281a716bc81e95a311a644ba04ec5af013a459ca1280d306c20e641318d1104860b7a069c09d25fa06ea058d2e10e423ae4a128d6a80c307742d79120807f018404d80d3004601841d884e9007e139cba186892caa02c400789e708ea1b8c28b40b189c6034c01180610342085ca60803f09c6034c011806109d2068410b80d10d120ec4ba196552b1e12d42f2943d26f611f405840c78fd23462058d83d11a6462a030c0d3004614f4030861f1a9613a4273845309c640d430883af03b5018601f80d3004614f41dd82dd297e139c058861100c202240c486712cc2605a030c0231e3a5cfc1d7853d09ce138c24f8d4b085a05cc28d88bd0dc60fb48db87c70b9e4e94722812b0466061489a84370abe219c42f882f0f4218340308291018e3bda0c2d091222e1f8c89540b189d2139c0c680b118c2637cc0b40d38c22077401f8dd124de077401f92151ba2034c384871b240a509400040d383ba00fc90a83bd29661a241a98dfd2caa0f04258958f26f6034c27194c100ce12d46e8818501de1c9416f851503a506161a994c100ce3744a1292130e4a053e13881da81370ea40bd403f8e42053c39f86570e7600fc1de94bf0776195421d86b70c22605c151921707f62284209827d0135053e390871f0ee2138c34f86b70d56139c274814f03660eeca5f865b091a118c2568c61025606143e3851e8367053c27386110d561a7c3b887150e421c7c32c81b3077a0eec17c81b50a0e34a46de41b3841a06cc0efcb5b0432008a0d9c20d0c22053c355869f0ee21c54390806d1822087425a854f0365053e27486b709c61c540a788f104be0e5c1ce8395041a0864133414f8e421c5434f86ab029e18443b88d690cb6119c23181190dde077c0c4823500461f740009425224108d694a800083bf118c233811903be01520a7d4a90a9e053c3a0420d89d2139c0c48c611ba21adcbe2871f1a52184427187710e2a1c84036820d165236f411a822106e2069c4638da5269108d684e838b227a454c2f4881d0ce6192ca088cb4841b374435b8611079a138c390806d11e209dcad188d322a106ce1d780008243612481a86c080cf1a9c03340cd8ec60052013c1810429009618180108047009c066802302421cec3b8875b0e0a00540128a9107220e3c7b288bf152e0c2c54c8d7710762a4a012c121004e1dc400a87050eb61cec0d9820d07220e3c7b288bf15520c2c5558d77004908360d98023154506ce0908771019a088c1b980270de604843ad8771002a1c1439d8a3f07220e3c7b288bf061635dc0d991e70419048611a81210532009c44488d50efe470c1064299846a0b6c39f8027030e033454c829905c605dcbe88a9d0ac63d9439785551272244a171c235004e0334947909911aa2a6c3bf955727722a4a14cc0cd004e184c30e8a9d21322a6a090c023154608d4090866b1126555c1f683dd0e7e009c55286652772164446588c31086468cb5982e306320ccc19a83e4824308d401384870fda230c8d182f102422aac93d928f05320c62090c73f004e1fb446191a305c60cd409042f1804e033454786f3046a2aa4361817715550b8e01380cd151e1bcc7b28aa924ce1b0c33c8aab155e1c1c45f42359566009c0668aa10de608d457587ed11921ffc34194c8846b033455083730646009c37980452aae091456783432f224e82066c023046a033456182db85b6230c8d1802311122a8a16dc02700461fb49dc8abd2aae04da066c2350046009c39d87710eb60fcc382801515460ee455e80cd0fda04dc46588c90cde4bcc42c82db157200842de87890e06055c37f83190b9213b4472840324aa156487983670a5908d61d480150ee20ea40bd8015046a1d0c13ac72130c108d610283a9065a4bfca0d81758752)) (q (ReplayFast.packedGroup 6 0x17e08980bf1932023409b8a09141a230c95795cb1152063c22b845900be0ca4195832330ce2f8c0ee946280bf044c05f8c99011a04dc29c86f317c60ea4c30805f0911023608980bf0362308c193808d1932069c0f4850911864bdc9579415070d023608980bf1846023446191f703cd023605f8113030a008c0d196690c8a1614128868b0fda3274449861d011a107c5f18cf529f1094608980bf184606c40c28023173a5c5c9ad8c9d25ee0114467955503d21d7c0d38ca12fde633c64541e9822602fc67a874a83cf4c7459e41b1903a02fc089818500465f740d3856309fa244ca1c812717c61bcca2688c90ffe10c46114185830a20740ee8113017e0d9464c897b031e308ca22920928e9061608980bf06ca32640898709017e158c9fb856507ba180c6db853b193905e69269558822700bc38292c507e61dc408980a1284e1694b5d8137182e306c5bb84870bc24a02089c113284e04dc38287712d76001c40e83f3005e0c9c3818179030a13cc28489b925ee4d6c5cc4185992a5c5c5cb41798b1a231cb8b8c948227001c40e877107e64b143828687005e1cec01185a91922052c11380151f16324c0e58db30c8a050c274810501f260c407283d881e320ac99a93c8817f03c41338003004602fc3ab81b1030e089c44a817910522e5c5bb919d0eca2da205fc1b1058603c401182670006199c0c38227112a20a41e4837102264f240c280bf17761bcc8e192911186307c8d18613257e4aac2f8881c817f03c43ab82672e1e02fc203418581e2008c0c28266822703c4011822704ce225441483cb06221f440c381b10e7e063c0d681e703d2306c0a580b9103a044c98a4179912a1e143f586670d0251a418982b72e16346445582e711aa0b5cb48877f0f321fb43e9825081e306c408b82850d020684133827711aa1dfc07897db0b0a20743f686fb2cd211340bc875706de17f436d40f18362068408b80f1013609d424440f184ee23543bf826704ae1bcc58284c51145026e04d80f084ef06c408b94690509095e133940311a61d220d8c291036204dc1338257146209dc5ed828325de1d7c40e8265260e235c404944904f90a0e0d8813704ce095c5188bdf0cf20a0a148c1b1026e099c12b8a3117ae19fc141d38b16090a0627f873d0e0e184c3108564817f187405f4277826e01e4133425784ee00420d8c13704ce09dc00880030a9627b437e832729a20dbc57b813f1392224c022861d0d16494446983f104ae06c42c2841f2d8d09de13b813684fb5fbc011427784ce24a434742678ef6099c09b806b0c65099e133877b0dfa0ea43bc82ad0c66373c3ca811704f9099e319877b04ce01ac09b42678ef6222446d87cf11b2491413b832d0e7e1dec3ab82670f2a5ca40119463044e063c8e48f651039099e3bd86fd27a2099c3c042778ef61de431985eb0f2a09dc09b978304fb4b5c011427780d61dea133c2650ebe1c32131c2630e5108761f5936d0439098e1cf872a849f415494185a684871a1c3b887050e7108d638f861d2089087e30987070719080e6bf8d9483f31b843738563030107162d0973c8357468cb9292990b25064e6118c4b18722304617400d86ba00320b8d2c90e3a438a0b6d2310e3a3682088c11100450556c5c91788243557c594411d88061f2208dcebd1afe1b02088d6d52241043635596de81eb1c6446940a1814200bc96283d10b51037e337956d06fd0286011802f258a1dc43ad83f301ba167c243801101be21fc3bd888701ea02849d3875f01ca055443882ef0fd2205462b93570a821ed206fc3f3090e0044331875b258a167c06e8771005e1a4c38286f101be0ecc1138223002a1d1c467882907920dc4393813d014503d6962859f01ba1d6c3b8802f10fe1dec443889701420dec28683b31029039630985e509661b0206fc6f10ea62df45bb939716f5037696285a50b3e1dc401085bd06fd028629e80dd01420d9401140dd8a7a4e3c3ad8383077216f4011881d01be037443f40df83f2008a06ec33f0b0d02861c1853d0eb60ee40118193271e02842de877b274e21d497b88ad0021028e22286230a490286279853d0046064c193946d100e215ca3b811b288d027e09a861880b7064c2d997fc80770284b67809f1bad00be38283f300764b1405180dd00b600bc01d80a3258a03740d6859d004616642ca80df03b633bc975807d290662b43b1822281bf00bc01d80a301ba06b41d740dd89fe1a1c8ee96690c8a11ac23480cd14d61472066d74703a5028e962859d0b2a00ec34384ff0ee23fdcb3382f52a9a147405181c101a5028e8ee96690c8a11a4aa9907914d5019601181db25d649aa01dd31909fe00ec03281c531165c9c05185810386008cc6280cd315a33f400240cd89fe01940e280a3019a1602051c57d25890196c4598c5007600bcb3496470b2a028c3b180648147008c08e83af07f90196b9380230e763b5c32280e5036900ee3438183037a4774c4596692c8e4bfc32284690b2a29ac04b93f6805f04fc72384ff080259a427f84010e761bbc017840b2d4a0cbc19c803b01461a741cf98b9210e080c09f95470e460d8c0e081c70c4a1794141804b203a037414a908d1f4a3a848328f4b00ca547206ed02520260042051c771035613fc34390870ece167439d86ef06620cbc6ba803707d2) (q (ReplayFast.packedGroup 6 0x538a00dc01b004600c42b5944108960194039807f25fe0c34118800f2a9a599c04b86c117a23684c3095692b3a015c804407f803600c4225806500e651040dd4073a58a1cfc0d2839b00e63ddcb5391ed2766390c17f81b50d822f4403f875f0e2e542c04e4073872651042b5802300e649aa045c525078101d629286c080e74bfcaa680d280cb112c8ac803188961cfc00d815d004600c403296671e1e070488640658ee2077c058818c806315a42b5877108961cfc00d815d0e3a1c4c011873f00620194377838f24263eac7fc826b03ca599c78440658a22143c01d830d2a9a125c75980068077008c03283930ea100c6011852518ae47e466f87dc8037156439f81170342112c01d83110ad20bf400d87130e421ab435b86a1030203bcc3084db044208bc929809726f601cc52780310b76015e0038d01035d00c68e78882803700ec08b82fd0ebe10f42b497490896509c0d0873f0136036c03a86e10dbe1c5c018937b00360e94323864f05925b1c2518135024a4dcc0ea401ba6f6045cba4809b278e10f41c880570cba19bc35780070332463c8c0801b09ae0dcc5f44057822e5d2404d93c70e7e015c32686a30116145474f81cd0932001c68081af2315022e74f80970a39015e35c96c70cb6121406280568077509c2b481130896068408b873f0ad6030c389871d007635ac75c88ef071e57741c681d280771cfc089856b01861c4c0c098610896045c14281a103ba22741c1809700761bbc68884f10bbe14044498e33083202442f283130022238c1b790290b821bc43f68ac711862d443c88b0e8077025c1fd822f0e2603bc39f81810e3a112c199803b00e60ccc37680ef30c2112c08b82850342077439f83831cba179492f82b30b9a0324045815f06263fc47a38fa102ce04a20afc01111a60eb2039c66f30123974251403b8342045c39f803b09de35bc03983971bad030e2259331045e030c0a4c4151c69044e22581a1022e1c8438d8723001e026c360981311de081caee866f0226126a03ac0751f02368c69a40db822e15a4ba481a100661b8419a8f811add030e990844b0066030c08b8285034207741c18221045a08bc7198e2b001e025c20a84090c2e1c9c26a84ef0dee612433b80910626036a048cff121723bfc7a38fa102d6024206dc8e306de40a437893f51cfe120a061c11701360684335889307be011430e803d089600c4360955708861454b6380c32c72074a01ec61d008a19ac34492d5082e26ea018d6f5054e494c01892328067045c04d81a10e7e0e9c1d0823d04b205242ef8d2b0dde1bdc06d82210396045c0d085df0a3a026cba493c7050a0774019800701be112c8ac403388de3fb4019815f007a234ca0981a6807b00f47b440db8292339c08481172e920b240d081731c9a057c01980db0d2a033206dc1a1316e045c22580db0c9105ce10c938d0b4d05260d0873f31be4cd499086250e2e0fec0c0938d0896086209bc3410d960d2200cc2bd057e006208ec3b11121044e0e985150bb5012602487b4813f027c2cd4103850a164a07dd00520923aec0c88f6280571ecc3df881106460dcc01588990bea1ff43ff91f7104a4c743e6978301e34d34011402b8f6620441b98ded002a00ac078955702e64382078d557008a224cb208f6501761c4c688402b8f6620441b987bf026a00ac3e6931d2e32011430e91f7077a3f6c410819d20ba0742015c033026a00ac26587b30a061efc07781a5066a1bdc1d28125058605043f98811062651fc1b997a1078d02ee05d80a1017f5fbc08f40bb8f9a1f7c00387b9274e21d497b87bf263a2042050c7df000e1f1426b80bf0046028408f80bb0f71028600387c509ae1f7c2ac80a10e7a02fc2d780f1230205740a48fca81e316bc01196392696611408183bd224102fe3ef87c5000e135c22780bf0ab202840d180f126966114b3481090cb2204414087c90cf60d1c146826530321fca078c0070f8a135c3ef80bf0ab202840d180f1230203ec2b59669082a4d9a07dc1a30f8a1f7c04086d1050204748b640f1800e1f1426b85590142068c3e69669083e05b440887b3062215ec3df40bf8fbe1f1400384d7089e02fc07881a32a8e591cb3493f710220a0432c864d27de1f2433d92cb08060d1c146860322da09943f985652bce0ebc20240f18f8a001c26b81a70b4e45f205fc7df0f8a001c65d80bf0f7225a43e485e50ebe184c38393ef0e56503cb3040bf90221f143e6800705021f242e1867b277e1efa050c0070f72069c435405f90c64e9c43e400780be02fc3e080a1000e2072050c05f017e1f04017878d01f6008c0508527026e4b141f9875b0ee20cdc2ea877907521504102817b1a9a03c207dc05f017e1f0407d9427026d03ee02f80bf0f8214f402f80bf0f821dc402f8797017e1f04290873b0ef61c14b5d8795319e1c342f2875f0c2608dc3778725011b1404b25405f822602fc02f8be3011a04dc07d8c230126008cc6598b3167903ee08980bf1ae2017e046813700be06b408980bf07520cb4bca93c902e62cf467a91fb056a20e4451405f822602fc0d38113017e308c08980bf03d2233c41488c3255e232440487ff1932017c40e80fb17c61bcc31583730862008c1e3818519164b64367820128fd0616188808d026e044c05f925d23f503ee04680fb026d) (ReplayFast.packedGroup 6 0x11ac22f80cd302503660e0801481a700bc1de4041801e0102009c77f1252004a014c1170d1662140d197ef1b4e0a04b23865908d6084c0ff80293032034c906804480530334ba3813f0051034e234864509fe1cf453593f70a3a05b409f888f00510326383868b0ad615a438d87170a4a1f6cc2486c1163658e2063c02f2f5202f2062c02f0ec9030e01781768163001caab90288157005c0d08488813b46dc249409b8d125efc2a489e10ebe184cbb492828123011430e8fe90e5d01cec2b9486807716442c58832805f00bc039803a810f199c008408382a2054a039c07307a101f62c8858b106101ce96285a30075019ea848ff70265014615c82bb0b9500ee01d875a808f4fbc37584eb092900ee34387710e0a4b1403380730076090c1088213041601f409f856b0ad2011c00381d3016a129420a9848808f1dc429e87050ad201443af843d0ad604fc12181dd005e11bc02384dd09be021c04184a503a5020e26a8ec906721b040418723238a392478d88a4808f1dc4382846f0ad201442b5813f0ab20ce401780870b7221ec93b804703a656e4360872304c1011e02384a501f63d8c7e693a71ba9021e04e81d3094a012a028c0510fb23f7c2f240838d82184cbf587231dd501f63b880670e0a0fe401d824307e604fc0a1807589da21b201dc07300ce00ec1dc407380ce4b1438287710d0e00bc1db85a900e60fe4392807d014501ce0178771258a1db42d440678ee2019c51f822280cf019c3b8853d0e0a00bc1dc801b002e1182033d2c5005e112c3b8822280c3184c3af852b05461c9a01dc771005e0ecc00d8017065a0ea462b882b12e219c41d2403580360cb41d4882b3145009e083802680671efc18987f2804f005c00d82310306483c72b801b002e483c11881830d6239d200dc0170036112c01380330a324b141e082c300461cfc9e6842d043a1f72019d2c500461cfc36f81e100020e4c019803b0fba144c0e78035041a019c3924035806a12540034033ab025c9c6dd82630a3e074c03e923a804f006c22592c50046005c01993ef0bca009c2ef850300e6390c1398060804f112c962802703be10b428c40278046036401340738036005c22583ea806700cc2ef842d0a3d00ce28d93cd085a077a00dc017003600cc2d583ea806b147c0e78eb280671c143b883f301ba0c7c39285411b0a64c422981428037005c39f84e709d2006c96287050ee21d6c1f98a3f063e12bc3188725117a563ca1e869b26f60b241cb877c8037008c00b85ab003600cc35b86b50e5a560401f91208067006c2d58023006600d43ee803f028d00d6344873f078237dc0b0816305860c24383808322fd00ce2d58023031a009e95188b2803716ac00b820d087e1a9c3969581007e456200bc01b006a1d6c013856b0ad251042d5801700ea06340398033041a4562039c525022100ce39f85752982001c344833b00e63aca013c0350eb6006c39f81a1004e00cc37081810dc215ac2b48057271a08540658f810811015e117800f0291009e01a81a1316e006c39f871301de060401380970a2a12fa013c01b006a0684c5b871301de021c02b8026810f016433784e32b2a0f9202bc5690e7e1c4c0d080350bbe1bbc07787210e3a62dcbc6801b07f608bc0d081170d121cfc9a08e9903b205941ca86ad248e096c05540278e26068439f81d32982009a01ac01b00ae068401a80870e26026c00380910cd6224c28a873f1a2205940ea409b8e7e35dc1cb825e8123021c390986108de015c032d42700c9021e02b9427022e006c04d80df007a01960328007010e0044243824b035e02c45e04087800e045c14280c5064602441b788d3116e17040618087168608ec5a840c38906030c2c440c5800e045c14281af0162120c3d280c38dfa0822058c087047620ec5f94091822e0a141b9824b0122021c25040918de6479a043c13100ba06da032c007022e0a14032808700fe1f943f492af104e232c0488373286d024600381af114604c49d387a4810f001c1b788d3010e024458787a316120a3c5834091916e5322043c7fd0ffe4abc464941702624e9c2c4407f8cd23462032c0110cd2031c438806509064e9c61c406591b251a201ac057022e006c116822f03fe003c04b81fb082a0f9c0438035007a3954371851c806b015c11781ff003607ec1f38289010e3f8c00780971c9608b420a81f7022e06840ee86890e7e0e0c389810d01de293c03286b700fe4214055803513be024404e85e31fa245cc8c48e611ecd02ae064811480ff09e40a283e480cb021c73789db1ebd015e00d873f00ae1dc438e815d0b5615d4032818b00eb553497f96671ebd01962d5802300ca0e4c9358007041a3454a6092b9219e3aca032c0070b56008c3ee820d29823f8428a8eb280af008c00d873f00ae150403284e709c601d42d596c509661c141f98a3f0bca5104028855326f601fc76b409d8156234a03fc1a900aa320203ac01b00ca4b1427380570ad65104045803f2661019600d868900ca4b14126856b0782028c03a40738d12102c2f2823280cb015c00d85ab01ba01cc34489bb2982465c0039441004639a40d481c32e8e0192039c5ab0e0a015c39f807307320e4c0a740738e7e075c0e9838f04e1015e00d818b2a9a025c02b92ff2cce019607283d918fd015e00d803182de)))) (q (q (ReplayFast.packedGroup 6 0x1a2c35e84d5083e016c0d3847e81b7555c01a40a1806a555c0a28125029203140a1931d103621cc00380a1274e5fbc08a40c5806a224c02281250292031408b81a1028e00bcaaa82b70ebe04cc9e8867d0fe2044c92c83ab313e0ea40bd9451049646dc327865901ed031639f80350c3a011433580c520aa3d94b03832d27e503160a28023006a0524aab80c30036069c0b2949d2b21016e22784510252466408a403581e204940a4803506e2031408a810b028a036c0a1931d0572206440d92f310e604fc02d93a70046001c08e835f0dce1bb40a680832562138c310824a823b072c0a4812502160514062811501e200d41b880db02864c7440d8873274e001c40c87e90572198c122922b05b21d7c05481332f5239e409440db875205ec03480c90342627ca91927502a9031607881250292036c0628143263a206c3e7815b004605240a2824d031e51d206dc0f103461172064c3a902f6081400d81e925fe05940ba80da806b042c07881cb024a198c0648143065a61841d4837d30c65334b8d95a7034206b401a40c9827e05240a28703263a0c9c15c8819102e206c922880910e651dc1b4802304ca1d7c09993d1028e054408e81672a8e107c01480c882cf051408a93a71cf2001c094845b09c608046b187d482a313fc08a93a71cf2001c0948151058246ba08ec133027e051408e8115274e39e400381292872116c27183d9040104762008da6821734ec078c1250396052408981b706461bd41b994c910021ff43ff814723ee209498e8143022e03c206bc16b004d02be37886f300f90276c1d810680a302fc05e4049804a2f02023c6fd01ad01060ed8a19016a3cf4024402d88b6027487a4019a37a08b4117841500260834237822103ba07dc0f8802d0032050c282885d255618dc46e810310521a2c09f8b290796212c188810b3056055c72e85e4805b07dc11081dd005a050c282883f0c6e356c08e8102805b0ebc7848221008200b40e481ef1d4e01447c18d9d0f4618dc0894041a63a04949b787a2803346f40138019039207347a98f091f563fe4718817723521a2c15a804101d100668de813f067200647ba8f33288a5db200cc33908de065405783011d023a2474781671baa38c429091a9263a011c00c857f07fe3ada057c195032e0ce41238ec51da604b4bb687b1263a1e6c05742479f060b740bb420d906607d62c4931d110d004e3bf860f0fda4ee4003928b002631c201fc22d045e10540fd81f703fe009c344803f26ce133a0f7c2dd1d4e3e0c78441af83de07f40fa81fb001103760b5820d22a216c48a640858e3e1c8c1588623004e21b41fd81e080f7001c0d388c700761ba40d74059804e05bc2ed403f80662ca404b9647002e13a411684e707f6138c0fd803f0a3a13a420a86e501ba1aac02c805500f605da02cc24702ed00feb2380170d121b8c3359287191a5cec87c80848067139c1fd822d09d22ca420a8009007e07ec39695450e56146435585170e0e04d48db86890dc6134c12a8058805f00bc01940bd805e02f2015c02f005502ee01780ba817f00bc05f40a1805e0282127c02f049d064e017819284a300bc6014101805e040208fc02f023d0936017897a826300bc09841b7805e06da125c02f05c9090e017826c847f00bc241423d805e238a11dc02f0ce508ce017842c843b00bc3804219805e33d210ac02f1015084e0178cb8800300bc00041a7805e069a108c02f0e1508360178db4840300bc6e241e9805e518a0f3c02f2835079601794be83c300bc2d741df805e26820ebc02f133907460178b2e839700bc44c41c3805e2f1a0ddc02f170506d60178c6e836300bc65241a9805e33020d2c02f175106760178bf2833300bc6174191805e32ba0c6c02f174506160178c6482ef00bc1dd4173805e0efa0b5c02f0b4d059601785aa82c700bc2d64161805e30e20afc02f1829057601789ee829f00bc4f54149805e20420a3c02f0fe5051601787de828700bc3e64133805e1f22094c02f0f89049601787be822b00bc3dc4113805e1eca088c02f17d904360178bd4821300bc5874107805e2c0207ec02f168d03ee0178b5081df00bc63e40e5805e32f2053c02f1959022e0178bb480fb00bc5ff4043805e3342016c3af1f56428c7a940278086008c1a980271d3e176c2238945005a5104937402d814e009e0218027005a3744aa692e2805b009c2b1950e804f01f40218353004e05f4ac486c11a86543a013c02f008600b406d80270115036ea87802f002e022e1de9158805b010c1d1802d2fbe022a053c5630bb5022e017802322b250ec053407d805e010c03e85db1d3e45642b58447011501f697f94c505ea060c73a4057805e03ba021c02f00fa19bc02b85db045a08bc2b98043082a1b8436f950922321cb4a278e4d085a0fbc04487690ce20e941dd800880af01f4bd5866f0ac615ac11f801700ae13b43b480da80af00bc2b585631d3e08bc02b809707f610243b480fa80fb00bca86807d1d3e08b411784090086105406e80e500ae02b400b8097063603ee75e80ef877606ca072d43911d101f603e86230ad2110406fcf1d0a2d01f6017950d113a001c0ee95b909de08bc08480fd0bb6158c8c581a70b16164403e87bb270e39cc0258ec31e5219fc46c82cd31a5037672a800f1e39036e017941e819b) (q (ReplayFast.packedGroup 6 0xfe2fc800f02ca013c01885590bb6543c02c969509ce552c10d818309a100c6007803f009e008c113803102ca013482680690462060c48940698d120204274810501f203fc8bd833b1c4e464433a8006809b158c0b24031a30e00c4829403f807e01a403e40438f4a221c111802b022e010c026407d8ac6461a01fc03f007601d2034c03b007e01a42d080758262088a034c00f00cb17e406b403f801e148406b803f000e116c271802b0df600ec3ae88d711aa21648de806509e614a41fb82012b050196c2e8e27055e138c33786890f4a0d4c6788d7709ca0ad49c18d9d106500fe01d8223001e00ec237852101ae045c01e806480770d4c01d803f002a017e3028f64807f158c01dc00f01ae01a401f803b0c3a01d201dc00f005600fc03480d7008e1d7446d8783027e127c0ee854130ba001c00a813d00fa1cb471a85590ad20d7c122805f09aa16e4469858b11ea00ea02fc0070056011c3ae88d524ee23643f486c1023614944208d9702ee017c7588f1100fe1a4203ec3710c2214c418886c080eb1a240ee85410c46018c39186110ade503c06580752321018e309813f12a2018c36f87172871018e3448353265a028c6d181771d9a018a034c03f0a82008c11380d3207500fe03e803f00d206240c5872c80d3552c0b4404f82c6009a01fc07d001e08bc116803f01ae1c240278572807f077403e8221067261740038085027e00fc0348f5d2006043c09680150f5607343e1819b1d6100fe0f8803e810b162c8c581ff22a901f6007807d010a022c050915902ca02ec82885471c9e31fa05dc22100d2008c76784c301f2599c9079344814301f4050823125fe05bc07c8c7f02ca151429f821c814304e40c48e4b01a5022e04280232d2a003c03e82210892187c0be81391c96034c0349159096e3b3a042c22f045a105203ec02701ae058c2b3822f0829003e2fc800f2fde3bf401180c3044e034c034c0d92075003e2fc84ff0e7a009c05e81e11b4e1914326846b08d2003c03486230c3a0fd49fb851d1a5604fc08c822280d31cb42b496c6801f17e401381e11b4e193432281a3017a01f4aa3800f00d101f6c988207010a5b1a034c13f2a8e1c8c066405b87ee15fc27a8006808717ac2c4402f844a0c5c1e5400b805e002c0158603047e1634021871d0142367a021c02f001608fc015858d0e3e184c30e804300b6008c1b2986101dd016e01590290e96230c8fb88cb248a0dbc0158487263a4f440778093011500be005802b047e163430e80af0e92233c41488c323ee23243ff88cb25e635743098603005e010c03e836f004a632c476931d2992008c080811701dd00be015858d0c3a02bc3a488c90ffe232c6ae86130c46189438e86b10d4a180c6cf83dd0a3e049c09d841501c2016c034802f021101a6015858d30b202bc3a488cb1aba264c4678829119a1e0c46192af25e614cc12481df00d2008c3a992e9020210bc6c6844d038622a49a68377290d01a608b825080b7049c015858d015e1d2446487ff119635741d7805b0a660434152802307f61d0a02dc109005602bc017c4310049002e005871f0c26189430e871d0d62180c017805b0b1202ec4198e4b075201a4b8d81bd0e8502ee309882d0cf2187425086630c0619b436a88850bae02861ee940e80b76184a0783dd1b6e33141b78ea518e100be005871d005e04fc9588234805f002c38f832f31de08e4005832f0e3a50e469e8873005e002c388871f0c46189438e86b10d3213c43728a7d073e001c226845b0aee063c8cf83591aaa03a406e81d307f6034a017c00b0e3e6182005c7110c26187438e86b30d621a64301802f030e229c02d86790df24a3c46c88d511b6357492292f3237a1f3c42885ed07ee099405d800b0142031494788d91aba14cc20d8df5004902860c380a10b96031608b802325ae0092050c2dd11bd002e94788d925e617b42f788dd105223548de8d5d11ae1be433c80a10a66002c168850481430b2c21c836e80171ffc37a85330a0a1ef4192800b106a5be40cb819509f202842ec40bb8f460c1c33180c5017620fc98e87b4818b21bc8d582e7089a115405c84cd10a502ee08b82c33032008c3da80b9044e07ac0a0814b24ca1e9a02dc1870f3e061c25482971116225a017c05b005e20b2050c4e1025d00d60508035251e426431788d517ea503463840a197ee055c379921f1879016e814803517ee3314c608b54806b1be433c93f521325292017c0e32ae22212015c035112600bc015861d0cd6011435c9655082e110429289c100b61b7c2b58518805f00d44498045005625743af80db005e46dc0a28125000e19a409985c3029219dc3458689028e092c09482b704de496422784031b7e18f202dc0350056036c0178145000e01144ae875f02660524245868b0d12051c0f98128805f1874468402b806a04940a480c5028600ac0118f7906e2016caab802e80b7187482a402f806a19ac0928149018a050c98e91f7104200ac0118a3d06221874017868b0d7a1354113881b0f065bac05d402b824a05240628143263a205c40487ff006a011412281dd00b6044c1d78373299215ec09b86c5005e51fc0158d8b2aae1c8429080ba80b704940a480c502864c7440c87e910860ae401a889307ba0114122861d0cd6028406d80070cd201fc16a81470622) (ReplayFast.packedGroup 6 0x1cf427f8da71dfa0a2c038801f08d611a41c788bf002a54243838135047a00dc33481b8802b1c4c377400590ba204c035857e8007000c00287090ac60054bee89130aca4f343098596802b0014007802b001608fc82a8371002a008c113850910520f2200ac02b047e16340018021012600540cc8185064e010c07e401580560084049800f000a002c82a8371047e163428492f7002a557436b8913024e04fc83e810d03864c740844021801e0014005905506e200ac11f858d0006008407e818d2f9a228a010c02b0b1a00142b184fd0e12142497b80210022041c9ad81d1005a35d4084402d8a12200c3798431024e1462010c02b0da606ec142931d0b250056015862f0cca197c04391a9000e555c0774005800a000c015802109fe02f400382190b224edc46588c3119a210c8fb8783002a135c8f296b280430014001802b047e142497b8015004220ec05891ee8043058407d931d036900560c280fd263a0662002c00300561cc40078005047e550406186cd003e0a2c00382191b4e045c060838f0b224edc22688bf11961c4c88c8707108621241ee81932d6603f4be48190800b00ac398856d0b1a05ac00280072aae40a489783a9015e0054ac284f301fa029c088861503310056015816101f603940ce83231ca10016015860f10f6163441d81b101f622343698023022e0692001c00f005600540038591276e232c46688cf248a1e0c4148021001608fc41d8003000a00b40da8017022e0a1407d80450e0e5e14a1b402d805620ec2c893b7118647dc0b0931d01f500160158015000e16449db88cd0f06008411f88cb1086158c00284d52d7a0f749f34005801e000c01385a116520f842068563005600540038591276e23343c18021001641543448d571eca001435e80891176405a002c6890c8a1ab4b6f93df117653040f28004804f1684594815907c2104439f8f6502320ccc16480d108ce0f946eb96de80070054003802b001e16449db88cd0f06008411f883b0016233c41488c3255e127c011822706ca15c40c78003004b186c82a4003804608fc01581b503d205840178002804311948cc8da7017e4e740114015af52005411f84232a82477401181bf038e089c12140158cde138cc04856d002a1cfc0378d77002e0b1c04f40158056003caab90290b1a1d2c46587e91aba15b40059283062239041f797a9016a02a433784e3301200540e880ef02fe0b4c2a882b7048a04342c981530ade297c29240158056003caab90290b1a1d2c46587e90ada002c00a836f0056003caab90290ada002c2c6874b11961fa400a80770046230c8fb84e30de20044c25832701f6071404e40158cde0ae40bf400f801e0d4c01f8025004e005401080d70e12158c9ac802d030e017c01a402d8042035c30988d0804300fc0138187007e00940138015007a0124344835303ba008400393b71186468c947802d0e0e184c97788bd00c21d641aa818103563da2016ca65187900861a9866f1c4e138c22d85f90042560c176802c809316442fc80072b0619bc271802101aa00b201fc025002a0d4c01f80d70ac6017c11140438e1e556201fc689007a009401f8563008603542b585690446028c292875925aa1b8438d83cf027e1f54095835e8087009c11f858d004a05dc8aa403f804e08fc2c69185004e0094021823f007a00fc02482230b1a505c46192af085e005409f940f07ba36dc301872d1e3a61743928611289e001c25c8d9b1b264e9c0ca88608093009c2c68487064e40a41b781790e9500fe021803f01dd010e344866b0c3a26ec483872d09d2039a01fc15f029e0574013858d0de2505c21788c90ffe010c114822b007e04341088373299214e49a18293290d00fe013858d282e230c9578043045608a4467882911964914421815f029e057445e81d102ae4f442c9804906220c54713803f000d01260ee804b078e0c741b8853500c61cb2021c58d282e233c41488c3255e0f2c1e4831106e2389c00392bb274e06d201ec025004e008c027803d047e16340699154807b089c0c3889510520f2c1888e27000e16449db88c32346240c4c74025804e00541d4803d0046013c04a82270d12199c0128187112a20a41e583111c4e001c2c893b7118a232c46184d51aba468c35f86c1111219ac3018048804b009c01e80950cce013c344849f0046089c00a83a9047e1634451860f1cfe232c43d84d51aba4ba44dd8559004a00be11386671cfe1634307887b25d210cc45188c3255e232c4218509105218ac9a68375005e075c0ef83770ec200fe9d38072804b121c0e180252366180c1ee80de807b009c01f8065047e163408b803d20521d2c46192af11922024021404582c203ec9e881a88087045cac18007274e163400a83a9171e4c4c27880430e0e1c240b0819d04764ce2021c11707521cfc03086ef046e0e3c85091590b4208ea01fc383022e040c013801507521a040c3803f01ae1c24a3483df11aa40a43bf87470fda529201fc187007e230c8d19297251e00ec9778c3c807f4ee4ac180068077499c1094031844e2192013c031007e00ec01385590bb6543c02c822d09ce239c20a805322321cb415481af008a1b8a01dc00f00ca0134003803f0076003c2d0802b00ea0174021404d807e00c42ac800f0cde17e406b985d09c6241c31283fb10d9))) (q (ReplayFast.packedGroup 6 0x482a856309fa006400b801b8ebe1dccb304019801e000c00680090eba23548de88d71012002c000905506e2005444d814106d6556400840178002158c3848596802b003c006800b0012001401180010e12000c41f88910dfa222446b856310124ce4a3f826502825d2c59485a10b2d0026002802300025f74007800b0012000c03c8015002e2f9401592aa802f000c03c800125de2fdc7528b08802b000c4cc8009800600340c3801518be19fc00488d5252e3032004c009001d00560068003030e2f34002802300021a2497785a102ae0054003866f09c649247f18d5705ee09a401a40159c12000a006c00500465f740004005801a001400180150c3a184c26c815720524a4200ac00f002a01b482a8000802b00140018001001e002c009c227112a20a4012400d800a000c000800f23762254481818f25ee230ca1093b911aa001ca9e80098016004a002c003001200144818821001a005c0018001044e466400a40178f6a01ac3d14015a6de204c33f83e300210036143934c8013000c113883f1ab62242002c00f0ada002c000905503ba3614907856309fa034c384822725e235f40b189550dde499423b84c30039000600b800101a60004011801502ca4bc400a800102ca005c711802f000a1a2c8a8858b000e19bc0d9813f07b600247c98fbd0382029403380550019001600a800102ca008c00b801f02e600140038d370036006443e80eb0f75006e011859301d6217200cc0030002466c0114005803e005c00180010046005400d89730006005400f80170002008c237817302ca20c443e8227290a2374414915125a2234a000c005002a007c007800b003200a416e803102d600840008215225244d42d8843722461adc860829b00663a9c01c80ed006e08cc7fc808f0fee568cad4875f03c64254210911b0bd21fbc2ae8abe806f07647a981ed0f523eaa019c1c91d7d00c60028017075e0064000803103fe07c40fb912f225200cc2d891228063001400c80290d1600545ca800f2216026470086ab0d6e138c44780f4805300640028017002a003c01d8021000200a40ff80310d6e0262010c017000a0eba00cc005002e005400c80370032005c00283af002a0084014d12f013601ea010c0210ebe17943428019000a005c01484bb02ee005c1d7800f0062380435682e90cb5008600b801f003200141d7800f0ad215ac390801500160084003955700761a24941845b1c82152427192dd0a2a46dcc1880f703fa083c020403b802e001400a803782d6015a00cc017000a0ebc00785690ad61c8400a8003003e149401b816b1c2200ec44f8d6b0eba00840d988d5000e07ec00c403b8bca02343104037801e15ac2b485250d16001400b83af00521c8438980150016035401b816d0d7a05c4b7098310c86082c0ff8dbd03aa087c09a85c6806f003c00a800b0ad615a42929283000e0014274805304f6008600b801f002a000c00d80210f4a162421c882c8053007c00b8005002a000c1d78037000e006c0108028806f067c059980b012e0762018c017002a003c00583af0366442c0b5928300f5001600780150016000c00f8017005e008400380310e420014041814d02a607e40bb86b7033e093c0044005827e003c00a800b0006007c00b802f0042001c01887210e2600dc12985690ab2555c69e878306be3af49159289049e1d7c72e800501e619fc22a803b09aa211c2df82210bf63ae40c7817703a6033ca708776807719bcc048d570c7d00de2b5813f0aae02b40a680b51cf64002018c13f28724ac4a8498912a8a080c2b785c907f602d43a781d2805f005c00a8003003e20c4419948511aa46f40fa402991ea1622010cd3d00ba21cc2c393a704ba212a00dc83300ba212a00bc015003602ac010801b050a000c00a800f003e011c3ae88d9248a1a04098802905ce02e401781a1002e002c0008dcf06e20a1c395805d2a12001c72681cf2f5205ac10b402f8006008400d8285003e04c400a8221015618dc014402d84ca09bc3af879e8053162400887a300ba13cc328847b000d008608b801b802a003c00d9695002e002c06484790051007e00a801f0042000c016802f03420a14340803b11aa1dfc9dc87ed000e555c29794a5272100be0118095044e2254aa48829174a0f24a42837111aa61843bf827e805b000c00a801f001e005c00581170046006c113889510520f241b880298e565514bbf944f03ce08cca84401f8052001c2c893b71186468c01080150006521400f8c668053003caab8021002a002c00180290057004c46a4029a90a4a3c9558d6d094d00860c38002803f152c6184015803e001c39e800f09fe02f402880c72a824a246bb856b0ad200540598241016d007e001801f0b2200849db88c3234600a4bf78281205900a600f8023023e15640184021803e164400180c3022e4edcb848284803f007c010884b0262030a010c0210f4e0c9400184ff008e21fc168956b0c724dbc1b98863104220241138369078e008c13283111a7200a432c92c28043003c036800330c2212c2c3806b10fd007e00f80210006008ca4288db0f9e23548de873d001e13fc08f824d002a063c190838928ea2242010c1a3003e000c77e8281000a135cc738897095201ac0ab401f8006003c0618117050a1a0493388d90fd2491408b8285035a) (q (ReplayFast.packedGroup 3 0x34007800b002a00040098022802b002400a8001000a1cfc2b1806f1eca0ccc04882aa802b0004002870900061a3408b8285002a1ed43d186fd005a1e0200ac00f00060004002800d022e0a143408709002a16240088d3d06e60c8c97d8db90282009c2b1806f00b6499200ac00f00060004002800d022e0a14340800b0626179c3b5400d800200143848122800b0014004cd3b0001001600a800f001a002c004800500460004001801725de00643da88970872004200cc0010bce000c44488d710121bf400085a11136048200bc00f001a002c0048001000613f42b19055002e1bf437c801b112d005e007800d0016) (ReplayFast.packedGroup 1 0x3c0018001000a1cfc006800b002a00240098117050a158c82a806f1eca0dc400383330b22024410486c50dfa479c00840138006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37549 : (runProg 6 (evenMask 217) (s37549,get4 s37549 0) p37549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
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
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37549 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R Z7368 u31 31),(R u1 Z5 1)⟩,⟨Z742,Z4493,Z742,Z742⟩,⟨Z1777,Z5410,Z1777,Z1777⟩,⟨Z2665,(R (R Z6536 u30 30) u31 31),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z170 68),Z3763,(R Z7575 u47 47),(R u68 Z170 68)⟩,⟨Z966,(R Z4919 u86 86),Z966,Z966⟩,⟨Z1948,Z5580,Z1948,Z1948⟩,⟨(R u53 Z2821 53),(R Z6728 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4088,(R (R Z7731 u47 47) u64 64),(R u68 Z372 68)⟩,⟨Z1174,(R Z5072 u86 86),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6034,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3014 57),(R Z6981 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4256 u91 91),(R (R Z7841 u47 47) u64 64),(R u68 Z581 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5220 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2342 u110 110),Z6322,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3335,Z7195,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3614,(R Z7435 u31 31),(R u65 Z23 65)⟩,⟨Z758,Z4550,Z758,Z758⟩,⟨Z1817,(R Z5452 u91 91),Z1817,Z1817⟩,⟨(R u124 Z2707 124),(R (R Z6590 u31 31) u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3797,(R (R Z7604 u31 31) u64 64),(R u65 Z214 65)⟩,⟨(R u68 Z1002 68),Z4951,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z5701,Z1984,Z1984⟩,⟨(R u120 Z2894 120),(R Z6838 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4136 u86 86),(R (R Z7755 u30 30) u110 110),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5101 u86 86) u91 91),Z1235,Z1235⟩,⟨Z2189,(R Z6099 u64 64),Z2189,Z2189⟩,⟨(R u124 Z3097 124),(R Z7028 u47 47),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z628 78),Z4311,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1496,Z5266,Z1496,Z1496⟩,⟨Z2445,Z6374,Z2445,Z2445⟩,⟨Z3382,(R Z7235 u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,(R Z7471 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z854 65),Z4632,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),(R Z5487 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z6644 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z302,Z3868,(R (R Z7649 u30 30) u47 47),Z302⟩,⟨(R u117 Z1062 117),Z4977,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2020,Z5810,Z2020,Z2020⟩,⟨(R u120 Z2910 120),(R (R Z6880 u64 64) u110 110),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z493,(R Z4170 u86 86),(R (R Z7781 u31 31) u64 64),Z493⟩,⟨(R Z1309 u30 30),(R Z5140 u86 86),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2228,Z6170,Z2228,Z2228⟩,⟨Z3158,(R Z7104 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z681 78),(R Z4362 u91 91),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5319 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6426,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,Z7273,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,Z7515,(R u4 Z153 4)⟩,⟨(R Z915 u86 86),Z4702,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1907 117),Z5537,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R Z6686 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z334,Z3926,(R (R Z7693 u30 30) u110 110),Z334⟩,⟨Z1135,Z5030,Z1135,Z1135⟩,⟨(R Z2053 u56 56),Z5974,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2938 121),Z6933,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4210,(R Z7807 u64 64),(R Z544 u91 91)⟩,⟨(R Z1339 u122 122),(R Z5185 u86 86),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2270 106),(R Z6254 u30 30),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7160 u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z707,Z4402,Z707,Z707⟩,⟨(R Z1734 u42 42),Z5361,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2608 u122 122),Z6486,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3505,Z7301,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R (R Z7392 u47 47) u110 110),(R u1 Z10 1)⟩,⟨Z746,Z4509,Z746,Z746⟩,⟨Z1789,(R Z5420 u91 91),Z1789,Z1789⟩,⟨(R Z2690 u60 60),(R Z6546 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3778,(R Z7585 u47 47),(R u68 Z174 68)⟩,⟨Z970,Z4928,Z970,Z970⟩,⟨Z1957,Z5661,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6745 u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4100,(R (R Z7736 u30 30) u31 31),(R u68 Z379 68)⟩,⟨Z1178,(R Z5080 u86 86),Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z6054,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z6998 u30 30) u47 47),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4272,(R (R Z7849 u47 47) u110 110),(R u68 Z589 68)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5226,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2347,(R Z6338 u47 47),Z2347,Z2347⟩,⟨Z3351,Z7200,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R Z7447 u30 30),(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4598,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u4 Z1827 4),(R Z5458 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R (R Z6600 u31 31) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,Z3805,(R Z7617 u64 64),Z228⟩,⟨(R u68 Z1010 68),(R Z4957 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2001 u47 47),Z5730,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2898 120),(R (R Z6847 u30 30) u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4146 u86 86),(R (R Z7760 u30 30) u47 47),(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1250 57),(R Z5109 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u47 47),Z6114,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R (R Z7035 u47 47) u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4322 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1532 78),Z5284,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2449 u112 112),(R Z6390 u47 47),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3388,(R (R Z7253 u30 30) u110 110),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R Z7478 u64 64),Z88⟩,⟨Z877,Z4647,Z877,Z877⟩,⟨(R u68 Z1863 68),(R Z5501 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z6654,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z307,Z3876,(R Z7658 u31 31),Z307⟩,⟨(R u117 Z1069 117),Z4994,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2024,Z5827,Z2024,Z2024⟩,⟨(R u57 Z2917 57),Z6904,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z505,(R Z4185 u86 86),(R (R Z7786 u31 31) u64 64),Z505⟩,⟨(R Z1314 u30 30),(R Z5157 u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2234,Z6190,Z2234,Z2234⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7117 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4374,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5328,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6440 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3446,(R Z7279 u110 110),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3732,(R (R Z7528 u30 30) u47 47),(R u4 Z158 4)⟩,⟨Z926,Z4708,Z926,Z926⟩,⟨(R u117 Z1914 117),Z5553,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2763 53),(R Z6694 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4052 u86 86),(R Z7699 u31 31),(R u4 Z341 4)⟩,⟨Z1156,Z5045,Z1156,Z1156⟩,⟨(R u120 Z2066 120),(R Z5992 u30 30),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2942 121),Z6940,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4222,(R Z7819 u110 110),(R u4 Z551 4)⟩,⟨(R Z1363 u31 31),Z5196,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6278 u110 110),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3259,(R (R Z7169 u64 64) u110 110),Z3259,Z3259⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z4416,(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨(R u106 Z1740 106),Z5368,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2623,(R Z6492 u64 64),Z2623,Z2623⟩,⟨Z3531,(R Z7306 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R Z7408 u47 47),(R u1 Z14 1)⟩,⟨Z750,Z4520,Z750,Z750⟩,⟨Z1802,(R Z5426 u91 91),Z1802,Z1802⟩,⟨(R u124 Z2694 124),(R (R Z6560 u30 30) u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3786,(R Z7592 u30 30),(R u1 Z186 1)⟩,⟨(R u4 Z980 4),Z4938,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1969,Z5678,Z1969,Z1969⟩,⟨(R u117 Z2845 117),(R Z6763 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4118,(R (R (R Z7740 u30 30) u31 31) u64 64),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5088 u86 86) u91 91),Z1182,Z1182⟩,⟨(R u106 Z2166 106),Z6074,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u124 Z3083 124),(R (R Z7008 u31 31) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z613,Z4292,Z613,Z613⟩,⟨Z1475,Z5233,Z1475,Z1475⟩,⟨(R u48 Z2362 48),(R Z6348 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3357,(R Z7212 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R (R Z7452 u30 30) u64 64),(R u65 Z31 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z4614,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1834 4),(R Z5473 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z6614 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3833,(R Z7624 u47 47),(R Z254 u14 14)⟩,⟨(R u68 Z1016 68),(R Z4964 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2007,Z5752,Z2007,Z2007⟩,⟨(R u120 Z2902 120),(R (R Z6855 u31 31) u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4157 u86 86),(R (R Z7764 u30 30) u110 110),(R u106 Z470 106)⟩,⟨(R u121 Z1271 121),(R Z5127 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z6130 u30 30),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7059 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z638,(R Z4334 u91 91),Z638,Z638⟩,⟨Z1593,Z5291,Z1593,Z1593⟩,⟨(R u48 Z2465 48),Z6402,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3417,(R Z7259 u31 31),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,(R (R Z7485 u64 64) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z888,Z4676,Z888,Z888⟩,⟨(R u53 Z1879 53),Z5523,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z6666,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z322,Z3880,(R Z7672 u64 64),Z322⟩,⟨Z1095,Z5003,Z1095,Z1095⟩,⟨Z2028,Z5856,Z2028,Z2028⟩,⟨(R u57 Z2922 57),Z6911,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z517,Z4190,(R (R (R Z7791 u31 31) u47 47) u110 110),Z517⟩,⟨Z1320,(R Z5164 u86 86),Z1320,Z1320⟩,⟨Z2238,Z6214,Z2238,Z2238⟩,⟨(R Z3206 u122 122),(R Z7132 u30 30),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u78 Z699 78),Z4385,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1680,Z5335,Z1680,Z1680⟩,⟨Z2573,Z6450,Z2573,Z2573⟩,⟨Z3467,(R (R Z7287 u47 47) u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3738,(R (R Z7538 u31 31) u64 64),(R u68 Z162 68)⟩,⟨Z938,(R (R Z4906 u86 86) u91 91),Z938,Z938⟩,⟨Z1931,Z5560,Z1931,Z1931⟩,⟨(R u117 Z2784 117),(R Z6704 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4062 u91 91),(R Z7715 u47 47),(R u4 Z351 4)⟩,⟨Z1161,(R Z5057 u86 86),Z1161,Z1161⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R Z6945 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4233,(R Z7826 u64 64),(R u4 Z560 4)⟩,⟨Z1394,Z5206,Z1394,Z1394⟩,⟨(R Z2318 u47 47),Z6294,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7181,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z734,Z4420,Z734,Z734⟩,⟨(R u106 Z1752 106),Z5388,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2645,Z6502,Z2645,Z2645⟩,⟨Z3539,(R Z7340 u47 47),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R Z7420 u47 47),(R u1 Z18 1)⟩,⟨Z754,Z4533,Z754,Z754⟩,⟨Z1813,(R Z5445 u91 91),Z1813,Z1813⟩,⟨(R u124 Z2700 124),(R Z6570 u31 31),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3792,(R Z7597 u31 31),(R u65 Z207 65)⟩,⟨(R u4 Z987 4),Z4944,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1974 u110 110),Z5686,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2890 120),(R Z6803 u47 47),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4126 u86 86),(R (R Z7750 u30 30) u110 110),(R u65 Z422 65)⟩,⟨(R Z1205 u56 56),(R (R Z5094 u86 86) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6090 u47 47),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u124 Z3087 124),(R Z7021 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z620 u14 14),Z4306,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1485,Z5252,Z1485,Z1485⟩,⟨Z2441,(R Z6362 u30 30),Z2441,Z2441⟩,⟨Z3375,(R Z7224 u47 47),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3642,(R (R Z7458 u31 31) u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z843 65),Z4626,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R Z5480 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),Z6630,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z3841,(R Z7640 u47 47),Z281⟩,⟨(R u53 Z1032 53),Z4970,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2013,Z5795,Z2013,Z2013⟩,⟨(R u120 Z2906 120),(R Z6871 u47 47),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4166 u86 86),(R (R Z7768 u30 30) u64 64),(R u78 Z478 78)⟩,⟨Z1288,(R Z5133 u86 86),Z1288,Z1288⟩,⟨Z2222,(R Z6154 u110 110),Z2222,Z2222⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7081 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z644,(R Z4346 u91 91),Z644,Z644⟩,⟨(R (R Z1600 u91 91) u96 96),Z5312,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z6416 u31 31),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3424,(R (R Z7264 u31 31) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,Z7494,(R u68 (R u65 Z118 65) 68)⟩,⟨Z905,Z4690,Z905,Z905⟩,⟨(R u53 Z1891 53),Z5530,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),(R Z6678 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z329,Z3884,(R (R Z7684 u64 64) u110 110),Z329⟩,⟨(R Z1101 u30 30),Z5010,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u48 Z2035 48),Z5958,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2929 57),Z6924,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z532,Z4198,(R (R (R Z7795 u31 31) u47 47) u64 64),Z532⟩,⟨Z1331,(R Z5171 u86 86),Z1331,Z1331⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7142 u31 31) u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4392,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1700 65),Z5354,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z6470,Z2582,Z2582⟩,⟨Z3498,Z7294,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3758,(R Z7562 u110 110),(R u68 Z166 68)⟩,⟨Z947,(R Z4912 u86 86),Z947,Z947⟩,⟨Z1939,Z5572,Z1939,Z1939⟩,⟨(R u53 Z2817 53),(R Z6710 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4074,(R Z7722 u64 64),(R u68 Z365 68)⟩,⟨Z1166,(R Z5062 u86 86),Z1166,Z1166⟩,⟨(R u57 Z2100 57),Z6022,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3010 57),(R Z6968 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4248,(R Z7834 u47 47),(R u4 Z566 4)⟩,⟨(R u32 Z1406 32),(R Z5211 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2332,(R Z6310 u30 30),Z2332,Z2332⟩,⟨Z3321,Z7188,Z3321,Z3321⟩⟩,⟨⟨Z738,Z4484,Z738,Z738⟩,⟨Z1770,Z5395,Z1770,Z1770⟩,⟨Z2660,(R Z6522 u47 47),Z2660,Z2660⟩,⟨Z3550,(R (R Z7359 u30 30) u47 47),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R (R Z7369 u31 31) u64 64),(R u1 Z7 1)⟩,⟨Z743,Z4496,Z743,Z743⟩,⟨Z1782,Z5411,Z1782,Z1782⟩,⟨Z2666,(R Z6538 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z171 68),Z3764,(R Z7577 u64 64),(R u68 Z171 68)⟩,⟨(R Z967 u91 91),(R Z4920 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1949,Z5586,Z1949,Z1949⟩,⟨(R u53 Z2822 53),(R Z6730 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4090,(R (R Z7733 u30 30) u31 31),(R u68 Z373 68)⟩,⟨Z1175,(R (R Z5073 u86 86) u91 91),Z1175,Z1175⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6042,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3015 57),(R Z6991 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4260,(R (R Z7843 u47 47) u110 110),(R u68 Z583 68)⟩,⟨Z1447,(R Z5221 u91 91),Z1447,Z1447⟩,⟨(R Z2344 u110 110),Z6326,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3337,Z7196,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7440 u110 110),(R u65 Z24 65)⟩,⟨(R u48 Z765 48),Z4552,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1818,(R Z5453 u91 91),Z1818,Z1818⟩,⟨(R u124 (R u120 Z2709 120) 124),(R (R Z6592 u31 31) u47 47),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3799,Z7605,(R u65 Z218 65)⟩,⟨(R u68 Z1004 68),(R Z4952 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1990,Z5707,Z1990,Z1990⟩,⟨(R u120 Z2895 120),(R (R Z6839 u30 30) u31 31),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4142 u86 86),(R (R Z7756 u30 30) u47 47),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5103 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z6100 u64 64),Z2198,Z2198⟩,⟨(R u124 Z3098 124),(R Z7030 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z629 78),Z4312,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1497,Z5267,Z1497,Z1497⟩,⟨Z2446,Z6378,Z2446,Z2446⟩,⟨Z3384,(R Z7237 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R Z7473 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z859,Z4642,Z859,Z859⟩,⟨(R u68 Z1859 68),(R Z5494 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z6646,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z303,Z3873,(R (R Z7651 u30 30) u64 64),Z303⟩,⟨(R u117 Z1064 117),Z4978,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2021,Z5816,Z2021,Z2021⟩,⟨(R u120 Z2911 120),(R (R Z6882 u47 47) u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z499,(R Z4181 u86 86),(R Z7782 u31 31),Z499⟩,⟨(R Z1310 u30 30),(R Z5142 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2230,Z6174,Z2230,Z2230⟩,⟨Z3175,(R Z7106 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z683 78),(R Z4364 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1623 32),(R Z5321 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6430,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3441,(R Z7274 u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,(R Z7518 u110 110),(R u4 Z154 4)⟩,⟨(R Z916 u86 86),Z4704,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1909 117),Z5540,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),(R Z6688 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3954,(R (R Z7694 u30 30) u47 47),(R u4 Z335 4)⟩,⟨Z1141,Z5034,Z1141,Z1141⟩,⟨(R u120 Z2059 120),Z5978,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2939 121),(R Z6937 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4212,(R Z7811 u64 64),(R Z545 u91 91)⟩,⟨(R Z1340 u122 122),(R Z5186 u86 86),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6262,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3247,(R Z7162 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z710,Z4403,Z710,Z710⟩,⟨Z1735,Z5362,Z1735,Z1735⟩,⟨(R Z2610 u122 122),(R Z6489 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3506,(R Z7303 u110 110),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3577,(R (R Z7394 u64 64) u110 110),(R u1 Z11 1)⟩,⟨Z747,Z4510,Z747,Z747⟩,⟨Z1790,(R Z5422 u91 91),Z1790,Z1790⟩,⟨(R (R Z2691 u56 56) u60 60),(R (R Z6554 u30 30) u110 110),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨Z175,Z3780,Z7586,Z175⟩,⟨(R u4 Z973 4),Z4929,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,Z5662,Z1962,Z1962⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6747 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z387,Z4104,(R (R (R Z7737 u30 30) u31 31) u110 110),Z387⟩,⟨Z1179,(R Z5082 u86 86),Z1179,Z1179⟩,⟨(R u121 Z2126 121),Z6058,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3036 121),(R (R Z7000 u30 30) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4280,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u68 Z590 68)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5227,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u48 Z2350 48),(R Z6340 u47 47),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3352,(R Z7201 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7448 u30 30),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4600,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u4 Z1828 4),(R Z5459 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),Z6602,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3806,(R Z7619 u110 110),(R Z249 u14 14)⟩,⟨(R u68 Z1012 68),(R Z4958 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2003 u47 47),Z5741,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2899 120),(R Z6849 u31 31),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4148 u86 86),(R Z7761 u30 30),(R Z464 u42 42)⟩,⟨(R u57 Z1251 57),(R Z5110 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2212 u47 47),Z6118,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7036 u64 64),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4324 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1536 78),Z5286,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2450 u112 112),Z6394,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3412,(R (R Z7254 u30 30) u47 47),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3686,(R Z7480 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z882,Z4648,Z882,Z882⟩,⟨(R u68 Z1864 68),(R Z5502 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R Z6658 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z316,Z3877,(R (R Z7659 u31 31) u64 64),Z316⟩,⟨(R Z1070 u86 86),Z4996,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2025,Z5830,Z2025,Z2025⟩,⟨(R u57 Z2918 57),(R Z6908 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z512,(R Z4186 u86 86),(R (R Z7787 u31 31) u110 110),Z512⟩,⟨Z1315,(R Z5159 u86 86),Z1315,Z1315⟩,⟨Z2235,Z6202,Z2235,Z2235⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7127 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4376,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5329,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6442,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3460,(R Z7280 u47 47),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3733,(R (R Z7530 u30 30) u64 64),(R u68 Z159 68)⟩,⟨Z928,Z4730,Z928,Z928⟩,⟨(R u117 Z1917 117),Z5554,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z6698 u64 64) u110 110),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z345 4),Z4056,(R (R Z7701 u31 31) u110 110),(R u4 Z345 4)⟩,⟨Z1157,Z5046,Z1157,Z1157⟩,⟨(R u120 Z2068 120),(R Z5994 u31 31),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2943 121),(R Z6942 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4224,(R Z7820 u47 47),(R u4 Z554 4)⟩,⟨(R Z1364 u31 31),Z5200,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6282 u47 47),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3263,(R (R Z7171 u47 47) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),Z4417,(R (R Z730 u31 31) u47 47),(R (R Z730 u31 31) u47 47)⟩,⟨(R u106 Z1743 106),Z5371,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,(R Z6494 u30 30),Z2634,Z2634⟩,⟨Z3534,(R Z7329 u47 47),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R Z7410 u64 64),(R u1 Z15 1)⟩,⟨Z751,Z4524,Z751,Z751⟩,⟨Z1803,(R Z5429 u91 91),Z1803,Z1803⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z6562 u30 30),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u1 Z192 1),Z3787,(R (R Z7593 u30 30) u110 110),(R u1 Z192 1)⟩,⟨(R u4 Z982 4),Z4940,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1971 u110 110),Z5679,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2846 117),(R Z6792 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4120,(R (R Z7745 u30 30) u47 47),(R u65 Z415 65)⟩,⟨(R u32 Z1184 32),(R (R Z5090 u86 86) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2171 106),Z6078,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3084 124),(R Z7012 u110 110),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z615,Z4293,Z615,Z615⟩,⟨Z1476,Z5234,Z1476,Z1476⟩,⟨Z2438,Z6350,Z2438,Z2438⟩,⟨Z3359,(R Z7214 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7455 u31 31),(R u65 Z32 65)⟩,⟨Z811,Z4616,Z811,Z811⟩,⟨(R u4 Z1836 4),(R Z5475 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),(R Z6618 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3835,(R (R Z7627 u47 47) u110 110),(R u78 Z263 78)⟩,⟨Z1018,(R Z4965 u91 91),Z1018,Z1018⟩,⟨Z2008,Z5790,Z2008,Z2008⟩,⟨(R u120 Z2903 120),(R Z6860 u47 47),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4158 u86 86),(R (R (R Z7765 u30 30) u64 64) u110 110),(R u78 Z472 78)⟩,⟨(R u121 Z1279 121),(R Z5129 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6138,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7065 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z639,(R Z4336 u91 91),Z639,Z639⟩,⟨Z1594,Z5301,Z1594,Z1594⟩,⟨(R u48 Z2467 48),Z6406,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3418,(R (R Z7261 u31 31) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3692,(R (R Z7487 u47 47) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z892,Z4686,Z892,Z892⟩,⟨(R u53 Z1883 53),Z5524,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2748 117),(R Z6670 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z323,Z3881,(R Z7677 u64 64),Z323⟩,⟨(R Z1097 u30 30),Z5004,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2029,Z5862,Z2029,Z2029⟩,⟨(R u57 Z2926 57),(R Z6914 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z518,Z4192,(R (R Z7792 u31 31) u110 110),Z518⟩,⟨Z1325,(R Z5166 u86 86),Z1325,Z1325⟩,⟨Z2239,(R Z6218 u110 110),Z2239,Z2239⟩,⟨(R (R Z3207 u110 110) u122 122),(R (R Z7134 u30 30) u47 47),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4387,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1689 65),Z5338,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2575,(R Z6454 u30 30),Z2575,Z2575⟩,⟨Z3491,(R (R Z7289 u64 64) u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3739,(R Z7554 u47 47),(R u68 Z163 68)⟩,⟨Z940,(R Z4907 u86 86),Z940,Z940⟩,⟨Z1933,Z5561,Z1933,Z1933⟩,⟨(R u117 Z2785 117),(R (R Z6705 u47 47) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4064 u91 91),(R Z7717 u64 64),(R u4 Z352 4)⟩,⟨Z1163,(R (R Z5058 u86 86) u91 91),Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z6010,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2953 57),(R Z6956 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4234,(R (R Z7827 u47 47) u110 110),(R u4 Z561 4)⟩,⟨(R u32 Z1395 32),Z5207,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2319 u47 47),Z6298,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z7182,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z735,Z4472,Z735,Z735⟩,⟨(R u106 Z1755 106),Z5389,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2649,Z6510,Z2649,Z2649⟩,⟨Z3540,(R Z7342 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7422 u64 64),(R u65 Z20 65)⟩,⟨Z755,Z4536,Z755,Z755⟩,⟨Z1814,(R Z5446 u91 91),Z1814,Z1814⟩,⟨(R u124 Z2701 124),(R Z6574 u31 31),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3793,(R Z7599 u31 31),(R u65 Z208 65)⟩,⟨(R u4 Z989 4),Z4946,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1975 u110 110),Z5696,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 Z2891 120),(R Z6815 u47 47),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4130 u86 86) u91 91),(R (R Z7751 u30 30) u47 47),(R u65 Z424 65)⟩,⟨(R u120 Z1215 120),(R (R Z5096 u86 86) u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6094,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u124 Z3088 124),(R Z7023 u110 110),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z621 u14 14),Z4308,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1487,Z5256,Z1487,Z1487⟩,⟨Z2442,(R Z6364 u30 30),Z2442,Z2442⟩,⟨Z3376,(R Z7226 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3644,(R (R Z7460 u31 31) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z845 65),Z4628,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R Z5482 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z6634,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z290,Z3854,(R Z7642 u64 64),Z290⟩,⟨(R u53 Z1038 53),Z4971,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2014,Z5805,Z2014,Z2014⟩,⟨(R u120 Z2907 120),(R Z6873 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4167 u86 86),(R (R Z7775 u31 31) u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1290,(R Z5136 u86 86),Z1290,Z1290⟩,⟨Z2224,(R Z6158 u47 47),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7086 u31 31),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z651,(R Z4349 u91 91),Z651,Z651⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5315 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6418,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3425,(R Z7268 u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3721,(R Z7498 u47 47),(R u4 Z144 4)⟩,⟨(R Z911 u86 86),Z4691,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1900 117),Z5531,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),(R Z6680 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z330,Z3885,(R (R Z7686 u47 47) u64 64),Z330⟩,⟨(R Z1102 u30 30),Z5011,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u48 Z2039 48),Z5962,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2935 121),Z6925,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4200,(R (R Z7796 u31 31) u64 64),(R Z540 u91 91)⟩,⟨(R Z1336 u122 122),(R Z5178 u86 86),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u48 Z2247 48),(R Z6230 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7143 u31 31),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4398,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1706,Z5355,Z1706,Z1706⟩,⟨Z2585,Z6474,Z2585,Z2585⟩,⟨Z3500,(R Z7298 u31 31),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3759,(R (R Z7563 u64 64) u110 110),(R u68 Z167 68)⟩,⟨Z950,(R Z4913 u86 86),Z950,Z950⟩,⟨Z1942,Z5575,Z1942,Z1942⟩,⟨(R u53 Z2818 53),(R Z6712 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4076,(R (R Z7727 u47 47) u110 110),(R u68 Z366 68)⟩,⟨Z1167,(R Z5065 u86 86),Z1167,Z1167⟩,⟨(R u57 Z2102 57),(R Z6026 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3011 57),(R Z6970 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4250,(R Z7836 u64 64),(R u68 Z574 68)⟩,⟨(R Z1418 u60 60),(R Z5213 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2334,(R Z6314 u31 31),Z2334,Z2334⟩,⟨Z3323,Z7189,Z3323,Z3323⟩⟩,⟨⟨Z739,Z4490,Z739,Z739⟩,⟨Z1771,Z5396,Z1771,Z1771⟩,⟨Z2661,(R Z6524 u47 47),Z2661,Z2661⟩,⟨Z3551,(R (R Z7361 u30 30) u64 64),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R Z7387 u64 64),(R u1 Z8 1)⟩,⟨Z744,Z4506,Z744,Z744⟩,⟨Z1787,Z5417,Z1787,Z1787⟩,⟨Z2670,(R Z6540 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z172 68),Z3775,(R Z7579 u31 31),(R u68 Z172 68)⟩,⟨(R Z968 u91 91),Z4923,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1951,Z5654,Z1951,Z1951⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6734,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4092,(R (R Z7734 u30 30) u31 31),(R u68 Z377 68)⟩,⟨Z1176,(R Z5076 u86 86),Z1176,Z1176⟩,⟨(R u121 Z2121 121),Z6046,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z6992 u30 30) u31 31),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4266,(R (R Z7845 u64 64) u110 110),(R u68 Z586 68)⟩,⟨Z1464,Z5223,Z1464,Z1464⟩,⟨(R Z2345 u110 110),Z6330,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3339,(R Z7198 u110 110),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,(R Z7443 u64 64),(R u65 Z25 65)⟩,⟨(R u32 Z766 32),Z4590,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u4 Z1822 4),(R Z5455 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z6594 u31 31),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3801,(R Z7611 u64 64),(R u65 Z219 65)⟩,⟨(R u68 Z1006 68),(R Z4954 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1996,Z5724,Z1996,Z1996⟩,⟨(R u120 Z2896 120),(R (R Z6844 u30 30) u110 110),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z436,(R Z4143 u86 86),(R (R Z7758 u30 30) u64 64),Z436⟩,⟨(R u57 Z1242 57),(R Z5106 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z6102,Z2204,Z2204⟩,⟨(R u124 (R Z3099 u122 122) 124),(R (R Z7031 u47 47) u110 110),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4314 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1498,Z5277,Z1498,Z1498⟩,⟨Z2447,Z6382,Z2447,Z2447⟩,⟨Z3385,(R Z7247 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3682,(R Z7475 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z864,Z4644,Z864,Z864⟩,⟨(R u68 Z1860 68),(R Z5497 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z6650 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z304,Z3874,(R Z7653 u31 31),Z304⟩,⟨(R u117 Z1065 117),Z4991,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2022,Z5823,Z2022,Z2022⟩,⟨(R u57 Z2914 57),(R Z6898 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z500,(R Z4182 u86 86),(R (R Z7783 u31 31) u110 110),Z500⟩,⟨(R Z1311 u30 30),(R Z5146 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2232,Z6178,Z2232,Z2232⟩,⟨(R Z3179 u64 64),(R Z7109 u31 31),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4366 u91 91),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),(R Z5325 u91 91),(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6434 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3443,(R Z7275 u47 47),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3729,(R Z7521 u64 64),(R u4 Z156 4)⟩,⟨Z917,Z4705,Z917,Z917⟩,⟨(R u117 Z1911 117),Z5541,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2761 53),(R (R Z6690 u47 47) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3966,(R Z7695 u30 30),(R u4 Z339 4)⟩,⟨(R Z1151 u31 31),Z5035,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2060,Z5982,Z2060,Z2060⟩,⟨(R u121 Z2940 121),Z6938,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z546,Z4218,(R (R Z7812 u47 47) u110 110),Z546⟩,⟨Z1344,(R Z5192 u86 86),Z1344,Z1344⟩,⟨(R u124 Z2276 124),Z6266,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3256,(R Z7166 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z716,Z4404,Z716,Z716⟩,⟨(R Z1736 u42 42),Z5365,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2611 u122 122),(R Z6490 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3527,(R Z7304 u47 47),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R (R Z7396 u47 47) u64 64),(R u1 Z12 1)⟩,⟨Z748,Z4511,Z748,Z748⟩,⟨Z1796,(R Z5423 u91 91),Z1796,Z1796⟩,⟨(R (R Z2692 u56 56) u60 60),(R (R Z6556 u30 30) u110 110),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z176 1),Z3782,(R Z7587 u64 64),(R u1 Z176 1)⟩,⟨(R u4 Z976 4),Z4935,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,Z5672,Z1963,Z1963⟩,⟨(R u117 Z2843 117),(R Z6755 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4114,(R (R (R Z7738 u30 30) u31 31) u47 47),(R u1 Z389 1)⟩,⟨Z1180,(R Z5086 u86 86),Z1180,Z1180⟩,⟨(R u121 Z2128 121),(R Z6064 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3037 121),(R (R Z7005 u31 31) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4284,(R (R Z7851 u64 64) u110 110),(R u68 Z592 68)⟩,⟨(R Z1472 u30 30),Z5229,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2351 48),Z6342,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3353,Z7204,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3625,(R (R Z7449 u30 30) u110 110),(R u65 Z29 65)⟩,⟨(R u78 Z785 78),Z4602,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1831 4),(R Z5462 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z6606,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3823,(R Z7620 u47 47),(R Z250 u14 14)⟩,⟨(R u68 Z1013 68),(R Z4960 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2004,Z5742,Z2004,Z2004⟩,⟨(R u120 Z2900 120),(R (R Z6853 u31 31) u47 47),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4154 u86 86),(R (R Z7762 u30 30) u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1268 121),(R Z5113 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2214 u47 47),Z6122,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7044 u31 31),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4326 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1545 78),Z5287,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2451 u112 112),(R Z6398 u64 64),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3413,(R (R Z7256 u30 30) u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3689,(R Z7482 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z885,Z4673,Z885,Z885⟩,⟨Z1871,(R Z5508 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z6662 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z317,Z3878,(R Z7666 u64 64),Z317⟩,⟨Z1079,Z5000,Z1079,Z1079⟩,⟨Z2026,Z5837,Z2026,Z2026⟩,⟨(R u57 Z2920 57),Z6909,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z514,(R Z4187 u86 86),(R (R Z7788 u31 31) u47 47),Z514⟩,⟨Z1316,(R Z5160 u86 86),Z1316,Z1316⟩,⟨Z2236,Z6206,Z2236,Z2236⟩,⟨(R Z3183 u30 30),(R (R Z7128 u30 30) u31 31),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z692 78),Z4378,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1659,Z5332,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6446 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3462,(R Z7282 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3735,(R Z7532 u31 31),(R u68 Z160 68)⟩,⟨Z932,Z4732,Z932,Z932⟩,⟨Z1919,Z5557,Z1919,Z1919⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z6700 u64 64) u110 110),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4058,(R (R Z7702 u31 31) u47 47),(R u4 Z346 4)⟩,⟨Z1158,Z5049,Z1158,Z1158⟩,⟨(R u120 Z2072 120),Z5998,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2944 121),(R Z6943 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4230,(R Z7822 u64 64),(R u4 Z555 4)⟩,⟨Z1365,Z5202,Z1365,Z1365⟩,⟨Z2295,Z6286,Z2295,Z2295⟩,⟨(R u124 Z3291 124),(R Z7179 u31 31),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z732,Z4418,Z732,Z732⟩,⟨(R u106 Z1746 106),Z5372,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,(R Z6496 u30 30),Z2635,Z2635⟩,⟨Z3536,(R Z7331 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z7414 u31 31),(R u1 Z16 1)⟩,⟨Z752,Z4530,Z752,Z752⟩,⟨Z1805,(R Z5430 u91 91),Z1805,Z1805⟩,⟨(R u120 Z2698 120),(R (R Z6566 u30 30) u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3789,(R (R Z7594 u30 30) u47 47),(R u65 Z202 65)⟩,⟨(R u4 Z984 4),Z4941,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1972 u110 110),Z5681,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2847 117),Z6800,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4122 u86 86),(R (R Z7747 u30 30) u64 64),(R u65 Z418 65)⟩,⟨(R u32 Z1193 32),(R (R Z5091 u86 86) u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2177 106),Z6082,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 Z3085 124),(R Z7013 u47 47),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z618,Z4294,Z618,Z618⟩,⟨Z1478,Z5249,Z1478,Z1478⟩,⟨Z2439,Z6354,Z2439,Z2439⟩,⟨Z3372,(R Z7218 u31 31),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R Z7456 u31 31),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z4618,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z5476 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R Z6626 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3837,(R (R Z7629 u64 64) u110 110),(R u78 Z269 78)⟩,⟨Z1023,Z4967,Z1023,Z1023⟩,⟨Z2010,Z5791,Z2010,Z2010⟩,⟨(R u120 Z2904 120),(R Z6862 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4159 u86 86),(R (R Z7766 u30 30) u47 47),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u121 Z1280 121),(R Z5130 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6142,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7067 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z640,(R Z4338 u91 91),Z640,Z640⟩,⟨Z1595,Z5302,Z1595,Z1595⟩,⟨(R u48 Z2469 48),(R Z6410 u30 30),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3420,(R (R Z7262 u31 31) u47 47),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,Z7490,(R u68 (R u65 Z116 65) 68)⟩,⟨Z894,Z4688,Z894,Z894⟩,⟨(R u53 Z1885 53),Z5526,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),(R Z6672 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z327,Z3882,(R Z7681 u64 64),Z327⟩,⟨(R Z1098 u30 30),Z5006,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨(R u57 Z2927 57),(R Z6916 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z523,(R Z4194 u91 91),(R (R (R Z7793 u31 31) u64 64) u110 110),Z523⟩,⟨Z1326,(R Z5167 u86 86),Z1326,Z1326⟩,⟨Z2240,(R Z6222 u47 47),Z2240,Z2240⟩,⟨(R (R Z3209 u110 110) u122 122),(R (R Z7136 u30 30) u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4388,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1692 65),Z5339,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z6458 u31 31),Z2576,Z2576⟩,⟨Z3493,(R Z7290 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3741,(R Z7556 u64 64),(R u68 Z164 68)⟩,⟨Z941,(R Z4909 u86 86),Z941,Z941⟩,⟨Z1935,Z5564,Z1935,Z1935⟩,⟨(R u117 Z2787 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4066,(R Z7719 u110 110),(R u4 Z353 4)⟩,⟨Z1164,(R Z5059 u86 86),Z1164,Z1164⟩,⟨(R u57 Z2097 57),(R Z6014 u110 110),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2955 57),(R Z6958 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4236,(R (R Z7829 u64 64) u110 110),(R u4 Z563 4)⟩,⟨(R u32 Z1399 32),(R Z5208 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2320,Z6302,Z2320,Z2320⟩,⟨Z3317,(R Z7185 u47 47),Z3317,Z3317⟩⟩,⟨⟨Z736,Z4478,Z736,Z736⟩,⟨Z1761,Z5391,Z1761,Z1761⟩,⟨Z2658,Z6514,Z2658,Z2658⟩,⟨Z3543,(R (R Z7353 u30 30) u31 31),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z7430 u110 110),(R u65 Z21 65)⟩,⟨Z756,Z4546,Z756,Z756⟩,⟨Z1815,(R Z5448 u91 91),Z1815,Z1815⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z6578 u31 31),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3794,(R (R Z7601 u31 31) u110 110),(R u65 Z212 65)⟩,⟨(R u4 Z990 4),Z4947,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1976 u110 110),Z5697,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2892 120),(R Z6828 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4132 u86 86) u91 91),(R (R Z7753 u30 30) u64 64),(R u65 Z427 65)⟩,⟨(R u120 Z1218 120),(R (R Z5097 u86 86) u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6097 u64 64),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u124 Z3095 124),(R Z7024 u47 47),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z626 78),Z4309,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1490,Z5257,Z1490,Z1490⟩,⟨Z2443,(R Z6366 u31 31),Z2443,Z2443⟩,⟨Z3378,(R Z7228 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3645,(R Z7464 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z849 65),Z4629,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),(R Z5483 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),(R Z6638 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z296,Z3861,(R (R Z7643 u30 30) u31 31),Z296⟩,⟨(R u53 Z1041 53),Z4973,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2016,Z5806,Z2016,Z2016⟩,⟨(R u120 Z2908 120),(R Z6877 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4168 u86 86),(R (R Z7778 u31 31) u110 110),(R u106 Z482 106)⟩,⟨Z1302,(R Z5137 u86 86),Z1302,Z1302⟩,⟨Z2225,Z6162,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7094 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4350 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5316 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z6422,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3427,(R Z7269 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3722,(R Z7500 u64 64),(R u4 Z145 4)⟩,⟨(R Z913 u86 86),Z4692,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1903 117),Z5533,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z6682,Z2753,Z2753⟩⟩,⟨⟨Z332,Z3886,(R Z7687 u64 64),Z332⟩,⟨Z1129,Z5023,Z1129,Z1129⟩,⟨(R u48 Z2041 48),Z5966,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2936 121),Z6926,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z541,Z4206,(R Z7800 u47 47),Z541⟩,⟨(R Z1337 u122 122),(R Z5181 u86 86),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u48 Z2249 48),(R Z6232 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7144 u31 31) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z705,Z4400,Z705,Z705⟩,⟨Z1712,Z5357,Z1712,Z1712⟩,⟨Z2602,(R Z6478 u110 110),Z2602,Z2602⟩,⟨Z3501,Z7299,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3760,(R (R Z7565 u47 47) u64 64),(R u68 Z168 68)⟩,⟨Z956,(R Z4915 u86 86),Z956,Z956⟩,⟨Z1944,Z5576,Z1944,Z1944⟩,⟨(R u53 Z2819 53),(R Z6722 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4080,(R Z7728 u110 110),(R u68 Z367 68)⟩,⟨Z1169,(R Z5067 u86 86),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6028 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3012 57),(R Z6978 u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4252,(R (R Z7837 u47 47) u110 110),(R u68 Z577 68)⟩,⟨(R u124 Z1435 124),(R Z5214 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2336,(R Z6316 u31 31),Z2336,Z2336⟩,⟨Z3325,(R Z7193 u31 31),Z3325,Z3325⟩⟩,⟨⟨Z740,Z4491,Z740,Z740⟩,⟨Z1773,Z5406,Z1773,Z1773⟩,⟨Z2662,Z6526,Z2662,Z2662⟩,⟨Z3563,(R Z7363 u31 31),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R Z7391 u64 64),(R u1 Z9 1)⟩,⟨Z745,Z4508,Z745,Z745⟩,⟨Z1788,(R Z5419 u91 91),Z1788,Z1788⟩,⟨(R Z2689 u56 56),(R Z6542 u30 30),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z173 68),Z3776,Z7580,(R u68 Z173 68)⟩,⟨(R Z969 u91 91),Z4925,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1954,Z5655,Z1954,Z1954⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6739 u31 31),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z378 68),Z4098,(R (R Z7735 u30 30) u31 31),(R u68 Z378 68)⟩,⟨Z1177,(R Z5079 u86 86),Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z6050,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z6997 u30 30) u110 110),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4268,(R (R Z7847 u47 47) u64 64),(R u68 Z587 68)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5224,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2346 u110 110),(R Z6334 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3341,(R Z7199 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3617,(R (R Z7444 u30 30) u31 31),(R u65 Z26 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4592,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u4 Z1825 4),(R Z5456 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R (R Z6598 u31 31) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,Z3803,(R Z7615 u47 47),Z225⟩,⟨(R u68 Z1008 68),(R Z4955 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1998 u47 47),Z5726,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2897 120),(R (R Z6845 u30 30) u47 47),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z440,(R Z4144 u86 86),(R (R Z7759 u30 30) u110 110),Z440⟩,⟨(R u57 Z1248 57),(R Z5107 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,Z6110,Z2209,Z2209⟩,⟨(R u124 (R Z3100 u122 122) 124),(R (R Z7033 u64 64) u110 110),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4316 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1499,Z5283,Z1499,Z1499⟩,⟨(R Z2448 u112 112),(R Z6386 u110 110),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3386,(R (R Z7248 u30 30) u31 31),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3683,(R Z7476 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z869,Z4646,Z869,Z869⟩,⟨(R u68 Z1862 68),(R Z5498 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R Z6652 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z306,Z3875,(R (R Z7657 u31 31) u47 47),Z306⟩,⟨(R u117 Z1067 117),Z4993,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2023,Z5826,Z2023,Z2023⟩,⟨(R u57 Z2916 57),(R Z6900 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z503,(R Z4184 u86 86),(R (R Z7784 u31 31) u47 47),Z503⟩,⟨(R Z1313 u30 30),(R Z5147 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2233,Z6182,Z2233,Z2233⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7115 u47 47),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4368 u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5326 u91 91),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6438 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3445,(R Z7277 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3730,(R (R Z7522 u30 30) u31 31),(R u4 Z157 4)⟩,⟨Z922,Z4706,Z922,Z922⟩,⟨(R u117 Z1913 117),Z5551,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),(R (R Z6692 u47 47) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4050 u86 86),(R (R Z7696 u30 30) u64 64),(R u4 Z340 4)⟩,⟨(R Z1153 u31 31),Z5042,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u120 Z2062 120),Z5986,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2941 121),Z6939,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4220,(R (R Z7814 u64 64) u110 110),(R u4 Z548 4)⟩,⟨Z1349,(R Z5193 u91 91),Z1349,Z1349⟩,⟨(R u124 Z2278 124),Z6270,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3258,(R (R Z7167 u47 47) u110 110),Z3258,Z3258⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),Z4414,(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨(R Z1738 u42 42),Z5367,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2613,(R Z6491 u64 64),Z2613,Z2613⟩,⟨Z3530,Z7305,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3582,(R Z7402 u31 31),(R u1 Z13 1)⟩,⟨Z749,Z4512,Z749,Z749⟩,⟨Z1797,(R Z5425 u91 91),Z1797,Z1797⟩,⟨(R u120 Z2693 120),(R (R Z6558 u30 30) u47 47),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3783,(R (R Z7588 u30 30) u31 31),(R u1 Z180 1)⟩,⟨(R u4 Z978 4),(R Z4937 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1966,Z5674,Z1966,Z1966⟩,⟨(R u117 Z2844 117),(R Z6761 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4116,(R (R Z7739 u30 30) u31 31),(R u1 Z392 1)⟩,⟨Z1181,(R Z5087 u86 86),Z1181,Z1181⟩,⟨(R u106 Z2164 106),Z6070,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3039 121),(R (R Z7006 u31 31) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z599,Z4290,(R (R Z7852 u47 47) u64 64),Z599⟩,⟨Z1474,Z5230,Z1474,Z1474⟩,⟨Z2356,(R Z6346 u64 64),Z2356,Z2356⟩,⟨Z3355,(R Z7206 u31 31),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R (R Z7450 u30 30) u47 47),(R u65 Z30 65)⟩,⟨(R u78 Z786 78),Z4604,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1833 4),(R Z5463 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6610,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3830,(R Z7622 u64 64),(R Z253 u14 14)⟩,⟨(R u68 Z1015 68),(R Z4961 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2005,Z5746,Z2005,Z2005⟩,⟨(R u120 Z2901 120),(R Z6854 u31 31),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4156 u86 86),(R (R (R Z7763 u30 30) u47 47) u110 110),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1270 121),(R Z5114 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2215 u47 47),Z6126,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3105,(R Z7052 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z637,(R Z4328 u91 91),Z637,Z637⟩,⟨(R (R Z1548 u86 86) u96 96),Z5290,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2452 u112 112),(R Z6400 u64 64),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3415,(R Z7258 u31 31),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3690,(R (R Z7483 u47 47) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z887,Z4674,Z887,Z887⟩,⟨(R u53 Z1874 53),Z5521,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),(R Z6664 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z321,Z3879,(R Z7670 u47 47),Z321⟩,⟨Z1088,Z5001,Z1088,Z1088⟩,⟨Z2027,Z5855,Z2027,Z2027⟩,⟨(R u57 Z2921 57),Z6910,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z515,(R Z4188 u86 86),(R (R Z7790 u31 31) u64 64),Z515⟩,⟨Z1317,(R Z5163 u86 86),Z1317,Z1317⟩,⟨Z2237,Z6210,Z2237,Z2237⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7129 u30 30),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z695 78),Z4380,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u1 Z1663 1),Z5334,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6448 u64 64),Z2560,Z2560⟩,⟨Z3465,(R Z7286 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3737,(R (R Z7536 u31 31) u47 47),(R u68 Z161 68)⟩,⟨Z935,(R Z4905 u86 86),Z935,Z935⟩,⟨Z1924,Z5558,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6702 u47 47),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4060,(R (R Z7704 u31 31) u64 64),(R u4 Z347 4)⟩,⟨Z1160,Z5056,Z1160,Z1160⟩,⟨(R Z2078 u112 112),Z6002,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6944,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z557 4),Z4232,(R Z7824 u47 47),(R u4 Z557 4)⟩,⟨(R Z1367 u31 31),Z5203,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2316 u47 47),(R Z6290 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u120 Z3292 120),Z7180,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z733,Z4419,Z733,Z733⟩,⟨(R u106 Z1749 106),Z5382,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2639,(R Z6498 u31 31),Z2639,Z2639⟩,⟨Z3538,(R Z7333 u30 30),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,(R Z7419 u110 110),(R u1 Z17 1)⟩,⟨Z753,Z4532,Z753,Z753⟩,⟨Z1808,(R Z5443 u91 91),Z1808,Z1808⟩,⟨(R u120 Z2699 120),(R (R Z6568 u30 30) u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3791,(R (R Z7596 u30 30) u64 64),(R u65 Z206 65)⟩,⟨(R u4 Z986 4),Z4943,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z5685,Z1973,Z1973⟩,⟨(R u117 Z2848 117),(R Z6802 u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4124 u86 86),(R Z7749 u30 30),(R u65 Z421 65)⟩,⟨(R u32 Z1196 32),(R (R Z5093 u86 86) u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6086 u110 110),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u124 Z3086 124),(R Z7015 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z619,Z4296,Z619,Z619⟩,⟨Z1484,Z5250,Z1484,Z1484⟩,⟨Z2440,Z6358,Z2440,Z2440⟩,⟨Z3373,Z7220,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R Z7457 u31 31) u110 110),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z4620,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R Z5479 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),(R Z6628 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3840,(R (R Z7631 u47 47) u64 64),(R Z277 u86 86)⟩,⟨(R u53 Z1027 53),Z4968,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2012,Z5794,Z2012,Z2012⟩,⟨(R u120 Z2905 120),(R Z6866 u47 47),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4160 u86 86),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u106 Z476 106)⟩,⟨(R Z1282 u91 91),(R Z5132 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2221,Z6146,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7072 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z641,(R Z4340 u91 91),Z641,Z641⟩,⟨Z1599,Z5305,Z1599,Z1599⟩,⟨(R u48 Z2472 48),(R Z6414 u31 31),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3422,(R Z7263 u31 31),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3718,(R Z7492 u31 31),(R u68 (R u65 Z117 65) 68)⟩,⟨Z899,Z4689,Z899,Z899⟩,⟨(R u53 Z1888 53),Z5527,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2750 117),(R Z6674 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z328,Z3883,(R (R Z7682 u47 47) u110 110),Z328⟩,⟨(R Z1100 u30 30),Z5007,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u48 Z2032 48),Z5954,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2928 57),(R Z6923 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z526,(R Z4196 u91 91),(R (R Z7794 u31 31) u47 47),Z526⟩,⟨Z1328,(R Z5170 u86 86),Z1328,Z1328⟩,⟨Z2241,(R Z6224 u47 47),Z2241,Z2241⟩,⟨Z3211,(R Z7138 u31 31),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4390,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1698 65),Z5352,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z6462,Z2581,Z2581⟩,⟨Z3495,(R (R Z7291 u47 47) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3756,(R (R Z7561 u47 47) u110 110),(R u68 Z165 68)⟩,⟨Z944,(R Z4910 u86 86),Z944,Z944⟩,⟨Z1937,Z5565,Z1937,Z1937⟩,⟨Z2806,(R (R Z6708 u47 47) u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),Z4068,(R Z7720 u47 47),(R u68 Z361 68)⟩,⟨Z1165,(R Z5061 u86 86),Z1165,Z1165⟩,⟨(R u57 Z2099 57),(R Z6018 u47 47),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2999,(R Z6961 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z564 4),Z4246,(R (R Z7831 u47 47) u64 64),(R u4 Z564 4)⟩,⟨(R u32 Z1400 32),(R Z5210 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2321 u47 47),Z6306,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3319,(R Z7187 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z737,Z4480,Z737,Z737⟩,⟨Z1765,Z5392,Z1765,Z1765⟩,⟨Z2659,(R Z6518 u110 110),Z2659,Z2659⟩,⟨Z3546,(R (R Z7358 u30 30) u110 110),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7433 u64 64),(R u65 Z22 65)⟩,⟨Z757,Z4548,Z757,Z757⟩,⟨Z1816,(R Z5449 u91 91),Z1816,Z1816⟩,⟨(R u124 Z2706 124),(R Z6582 u31 31),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3795,(R (R Z7602 u31 31) u47 47),(R u65 Z213 65)⟩,⟨(R u68 Z999 68),Z4950,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R u120 Z2893 120),(R Z6836 u47 47),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4134 u86 86),(R Z7754 u30 30),(R u65 Z428 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5100 u86 86) u91 91),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6098 u64 64),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u124 Z3096 124),(R Z7026 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z627 78),Z4310,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1495,Z5263,Z1495,Z1495⟩,⟨Z2444,Z6370,Z2444,Z2444⟩,⟨Z3380,(R Z7229 u31 31),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3647,(R Z7470 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z851 65),Z4630,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R Z5486 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),(R Z6642 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z301,Z3866,(R (R Z7648 u30 30) u110 110),Z301⟩,⟨(R u53 Z1043 53),Z4974,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2018,Z5809,Z2018,Z2018⟩,⟨(R u120 Z2909 120),(R (R Z6878 u47 47) u110 110),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4169 u86 86),(R (R Z7779 u31 31) u47 47),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1303,(R Z5139 u86 86),Z1303,Z1303⟩,⟨Z2226,(R Z6166 u64 64),Z2226,Z2226⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7098 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4352 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1603 u96 96),(R Z5318 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),Z6423,(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3428,(R Z7271 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,(R Z7511 u64 64),(R u4 Z152 4)⟩,⟨Z914,Z4701,Z914,Z914⟩,⟨(R u117 Z1905 117),Z5534,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),(R Z6685 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z333,(R Z3914 u91 91),(R (R Z7688 u30 30) u31 31),Z333⟩,⟨Z1132,Z5027,Z1132,Z1132⟩,⟨(R u48 Z2045 48),Z5970,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2937 121),(R Z6931 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4208,(R Z7805 u47 47),(R Z543 u91 91)⟩,⟨(R Z1338 u122 122),(R Z5182 u86 86),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6234,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7157 u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z706,Z4401,Z706,Z706⟩,⟨Z1713,Z5358,Z1713,Z1713⟩,⟨(R Z2607 u122 122),(R Z6482 u47 47),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3503,Z7300,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3762,(R Z7569 u31 31),(R u68 Z169 68)⟩,⟨(R Z964 u91 91),(R Z4916 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1945,Z5579,Z1945,Z1945⟩,⟨(R u53 Z2820 53),(R Z6727 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4086,(R (R Z7729 u64 64) u110 110),(R u68 Z371 68)⟩,⟨Z1172,(R Z5071 u86 86),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6030,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3013 57),(R Z6979 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4254 u91 91),(R (R Z7839 u64 64) u110 110),(R u68 Z580 68)⟩,⟨(R u124 Z1436 124),(R Z5216 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2339,Z6318,Z2339,Z2339⟩,⟨Z3331,Z7194,Z3331,Z3331⟩⟩,⟨⟨Z741,Z4492,Z741,Z741⟩,⟨Z1776,Z5407,Z1776,Z1776⟩,⟨Z2663,(R Z6532 u64 64),Z2663,Z2663⟩,⟨Z3566,(R (R Z7367 u31 31) u47 47),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37549 ok37549)
