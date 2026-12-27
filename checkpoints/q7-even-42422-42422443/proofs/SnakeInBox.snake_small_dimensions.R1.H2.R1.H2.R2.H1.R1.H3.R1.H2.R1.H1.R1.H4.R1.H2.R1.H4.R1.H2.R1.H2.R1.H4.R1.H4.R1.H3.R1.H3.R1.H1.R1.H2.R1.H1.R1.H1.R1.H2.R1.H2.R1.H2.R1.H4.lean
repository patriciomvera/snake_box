import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s19954 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131948912214044) (lf 90117) (lf 90117)) (node (lf 1466515) (lf 1044959918455324698) (lf 1466515) (lf 1466515)) (node (lf 136903762043033) (lf 90170691190816) (lf 136903762043033) (lf 136903762043033)) (lf 139104597410012)) (node (node (lf 909811796654784651) (lf 1144037459110920236) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12617908384) (lf 7674539165976971395084) (lf 12617908384) (lf 12617908384)) (node (lf 9003074085041039229092) (lf 108864268189756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342663)) (node (node (lf 117657945956486) (lf 9150548943038434689100) (lf 117657945956486) (lf 117657945956486)) (node (lf 44535388921869) (lf 7674566188674247294990) (lf 44535388921869) (lf 44535388921869)) (lf 1859787) (lf 3449251)) (node (node (lf 55528894341157) (lf 9372081021903331885156) (lf 55528894341157) (lf 55528894341157)) (node (lf 132505178579089) (lf 990906277163565076) (lf 132505178579089) (lf 132505178579089)) (lf 2023603) (lf 125353251864660))) (node (node (node (lf 1597587) (lf 1144037459110920220) (lf 1597587) (lf 1597587)) (node (lf 101716973625493) (lf 1022425978204897318) (lf 101716973625493) (lf 101716973625493)) (node (lf 16913268957) (lf 14765260832) (lf 16913268957) (lf 16913268957)) (lf 3416479)) (node (node (lf 927820697673220230) (lf 9298077846437966217268) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 918844288368394372) (lf 101164465455116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076843046387410583718) (lf 14765555780) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424599)) (node (node (lf 10805780629) (lf 9298239990318203011150) (lf 10805780629) (lf 10805780629)) (node (lf 130306960629957) (lf 7674737325460087685134) (lf 130306960629957) (lf 130306960629957)) (lf 16980484325) (lf 98959536390149)) (node (node (lf 3288670247) (lf 1022408384273760268) (lf 3288670247) (lf 3288670247)) (node (lf 48933972369477) (lf 990883187553255446) (lf 48933972369477) (lf 48933972369477)) (lf 16980582645) (lf 1135032459349426276))) (node (node (node (lf 1237127) (lf 98961684070444) (lf 1237127) (lf 1237127)) (node (lf 3825639465) (lf 12617277500) (lf 3825639465) (lf 3825639465)) (node (lf 193520556769360) (lf 122060555976740) (lf 193520556769360) (lf 193520556769360)) (lf 3195157)) (node (node (lf 10805715085) (lf 9371909858729212428340) (lf 10805715085) (lf 10805715085)) (node (lf 8486466157489704943750) (lf 114358605185036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905372803303) (lf 3408225)) (node (node (lf 33537319477269) (lf 1135032458745249876) (lf 33537319477269) (lf 33537319477269)) (node (lf 131406606508239) (lf 720657308400746516) (lf 131406606508239) (lf 131406606508239)) (lf 16040911055) (lf 138547391594524)) (node (node (lf 12416589993) (lf 1022431474152505358) (lf 12416589993) (lf 12416589993)) (node (lf 122610110881991) (lf 7969714100451206758426) (lf 122610110881991) (lf 122610110881991)) (lf 974951) (lf 138546786959388))) (node (node (node (lf 1646725) (lf 123151745450028) (lf 1646725) (lf 1646725)) (node (lf 33538661785629) (lf 1859806) (lf 33538661785629) (lf 33538661785629)) (node (lf 1013430876934635680) (lf 14899609648) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375413)) (node (node (lf 12013756563) (lf 9298276004821570879540) (lf 12013756563) (lf 12013756563)) (node (lf 14027399365) (lf 6936651389728249266190) (lf 14027399365) (lf 14027399365)) (lf 9150666052578913616040) (lf 3457387)) (node (node (lf 4228046863) (lf 9298239994716249522262) (lf 4228046863) (lf 4228046863)) (node (lf 62127843434513) (lf 990893083023835156) (lf 62127843434513) (lf 62127843434513)) (lf 1085498367919587536) (lf 1035926879268028468)) (node (node (lf 15973351590) (lf 1044959918052671508) (lf 15973351590) (lf 15973351590)) (node (lf 66526426882133) (lf 936833390257618970) (lf 66526426882133) (lf 66526426882133)) (lf 136905641107641) (lf 1008918473160097820)))) (node (node (node (node (lf 548875) (lf 1008923970718318620) (lf 548875) (lf 548875)) (node (lf 33538661834773) (lf 1022431475360464928) (lf 33538661834773) (lf 33538661834773)) (node (lf 1008925627905540248) (lf 846764695037116448) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1139544861982818492)) (node (node (lf 42334217805837) (lf 1135032458745249836) (lf 42334217805837) (lf 42334217805837)) (node (lf 4765294659) (lf 990879888347234316) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 14765490236) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 3825410071) (lf 9371972922318135263308) (lf 3825410071) (lf 3825410071)) (node (lf 12248998395249496195084) (lf 87970459942926) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8389533805) (lf 3391869)) (node (node (lf 88255274414894044227608580) (lf 9372063008604333998182) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8265082710607389065360) (lf 1044956069761974292) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1108019663920054450) (lf 136348368306260))) (node (node (node (lf 172037) (lf 1135032458745249820) (lf 172037) (lf 172037)) (node (lf 9002857884217955877012) (lf 1022418282294476848) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025162959) (lf 7969822192339821985828) (lf 123710025162959) (lf 123710025162959)) (lf 3178761)) (node (node (lf 3288473615) (lf 9371873829932193398836) (lf 3288473615) (lf 3288473615)) (node (lf 1026932878649892996) (lf 103363488743436) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500755045) (lf 14765572166) (lf 66527500755045) (lf 66527500755045)) (lf 3211609)) (node (node (lf 14563942553) (lf 1026938369496236116) (lf 14563942553) (lf 14563942553)) (node (lf 8117504253868195217548) (lf 122060555796494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999) (lf 113258757996572)) (node (node (lf 3825541157) (lf 1022425976460066828) (lf 3825541157) (lf 3825541157)) (node (lf 12544182333624451366932) (lf 101165136543766) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16980549813) (lf 1135043454465704056))) (node (node (node (lf 598033) (lf 1080962874132037676) (lf 598033) (lf 598033)) (node (lf 16711622837) (lf 1022435875957178438) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212113) (lf 990893084231794726) (lf 123710025212113) (lf 123710025212113)) (lf 3490077)) (node (node (lf 14027071633) (lf 9298167918430513791028) (lf 14027071633) (lf 14027071633)) (node (lf 5973286983) (lf 14765096972) (lf 5973286983) (lf 5973286983)) (lf 136904835915945) (lf 3391845)) (node (node (lf 10478020867438799962124) (lf 1117024657037197396) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 122609439662223) (lf 6936714443421567451156) (lf 122609439662223) (lf 122609439662223)) (lf 1958095) (lf 112159112134700)) (node (node (lf 24741897609229) (lf 1022401787740766228) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441649815) (lf 792718200973688858) (lf 119311441649815) (lf 119311441649815)) (lf 16712130775) (lf 98961684070428))) (node (node (node (lf 1384601) (lf 138546787287084) (lf 1384601) (lf 1384601)) (node (lf 1548469) (lf 990869992742436876) (lf 1548469) (lf 1548469)) (node (lf 1892579) (lf 12348538936) (lf 1892579) (lf 1892579)) (lf 3424567)) (node (node (lf 46732801187861) (lf 7896134317226884448332) (lf 46732801187861) (lf 46732801187861)) (node (lf 15638077641) (lf 82472901722126) (lf 15638077641) (lf 15638077641)) (lf 892971) (lf 3441009)) (node (node (lf 2214830105) (lf 9372081014206750490710) (lf 2214830105) (lf 2214830105)) (node (lf 101553310987325458780586000) (lf 990895282047123476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1085497268139327664) (lf 1116991671687872519)) (node (node (lf 62125695672361) (lf 1022405086409916438) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769429) (lf 10335272986) (lf 66526963769429) (lf 66526963769429)) (lf 1121531563521802424) (lf 1117004865827602460)))) (node (node (node (node (lf 1204357) (lf 1117010363385823260) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 1022408385884373028) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867454455960) (lf 972865486348337184) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 210015244697662)) (node (node (lf 79174300680324) (lf 1144046255204073516) (lf 79174300680324) (lf 79174300680324)) (node (lf 13624729795) (lf 990882087370522636) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 14496235582) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211601)) (node (node (lf 5972893717) (lf 1008919572671791182) (lf 5972893717) (lf 5972893717)) (node (lf 114912724082885) (lf 96766553096206) (lf 114912724082885) (lf 114912724082885)) (lf 7315693645) (lf 3506557)) (node (node (lf 1026919682161262724) (lf 9372081028500401651824) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 696403) (lf 990876590483390486) (lf 696403) (lf 696403)) (lf 8121131093) (lf 139646903238740))) (node (node (node (lf 1220741) (lf 1135033558256893980) (lf 1220741) (lf 1220741)) (node (lf 3825524759) (lf 1022425979412856888) (lf 3825524759) (lf 3825524759)) (node (lf 1144037465621446862) (lf 120957285416996) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3293449)) (node (node (lf 5435957261) (lf 1035926877187506228) (lf 5435957261) (lf 5435957261)) (node (lf 98531217821732469624815622) (lf 122055186432012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 122060556402776) (lf 66528037642341) (lf 66528037642341)) (lf 3342681)) (node (node (lf 10403070090) (lf 1026943867054456916) (lf 10403070090) (lf 10403070090)) (node (lf 1695823) (lf 675621312126959636) (lf 1695823) (lf 1695823)) (lf 8523735143) (lf 125353251864604)) (node (node (lf 7046897705) (lf 124809469067276) (lf 7046897705) (lf 7046897705)) (node (lf 1761367) (lf 114359276273686) (lf 1761367) (lf 1761367)) (lf 8523817079) (lf 98959536521244))) (node (node (node (lf 79791760605869320014184452) (lf 112155823800364) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1116994424494424216) (lf 124809335406672) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025113761) (lf 122060555993126) (lf 123710025113761) (lf 123710025113761)) (lf 3244321)) (node (node (lf 1812111379) (lf 9298185932829023305780) (lf 1812111379) (lf 1812111379)) (node (lf 7047028805) (lf 5903624714399380570126) (lf 7047028805) (lf 7047028805)) (lf 136904835899561) (lf 3359079)) (node (node (lf 2214813711) (lf 1144050653250650196) (lf 2214813711) (lf 2214813711)) (node (lf 8781587041621250719886) (lf 999889287162134548) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 13577312605488510992464) (lf 136348368306220)) (node (node (lf 33538124849165) (lf 846758100450377748) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798002144061571270) (lf 96767358402586) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2039929) (lf 1035926877187244060))) (node (node (node (lf 1138699) (lf 1080981565829988396) (lf 1138699) (lf 1138699)) (node (lf 1040447) (lf 7231790286609372577804) (lf 1040447) (lf 1040447)) (node (lf 57731139018789) (lf 122060556140600) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 83572884127876) (lf 1026932871938080844) (lf 83572884127876) (lf 83572884127876)) (node (lf 630859) (lf 7969687072256372719630) (lf 630859) (lf 630859)) (lf 811083) (lf 3391859)) (node (node (lf 15100813457) (lf 9150666047623862812768) (lf 15100813457) (lf 15100813457)) (node (lf 132505178595533) (lf 972858889278570516) (lf 132505178595533) (lf 132505178595533)) (lf 679987) (lf 1026932874152804428)) (node (node (lf 1450129) (lf 15234940950) (lf 1450129) (lf 1450129)) (node (lf 103971162662587912732344344) (lf 990906277566218266) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2072701) (lf 1080977167783411740)))) (node (node (node (node (lf 1204363) (lf 1035951066443415580) (lf 1204363) (lf 1204363)) (node (lf 93091568025196665124454420) (lf 1022435873675477028) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 190221015138330) (lf 107762877497376) (lf 190221015138330) (lf 190221015138330)) (lf 17114775774)) (node (node (lf 1171471) (lf 7896125296833490157620) (lf 1171471) (lf 1171471)) (node (lf 55531042086981) (lf 792710504392294412) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 15570108478) (lf 131407143297191) (lf 131407143297191)) (lf 3473749)) (node (node (lf 10268893333) (lf 1135020364117213262) (lf 10268893333) (lf 10268893333)) (node (lf 121510062301381) (lf 972855590743687182) (lf 121510062301381) (lf 121510062301381)) (lf 7315497005) (lf 3441023)) (node (node (lf 15503515811) (lf 1022399588180606988) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 990879889018322966) (lf 680003) (lf 680003)) (lf 8389566517) (lf 1144037459110920199))) (node (node (node (lf 188423) (lf 1144046255204073500) (lf 188423) (lf 188423)) (node (lf 11437512784544570687510) (lf 124809469427768) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1144037465621446862) (lf 107763145932836) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3260685)) (node (node (lf 9731956877) (lf 1144013269855010868) (lf 9731956877) (lf 9731956877)) (node (lf 127008023044291) (lf 107761535320076) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751488355205353373736) (lf 1818844) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473755)) (node (node (lf 15944730714125) (lf 1135030259721961556) (lf 15944730714125) (lf 15944730714125)) (node (lf 12322920480632667160590) (lf 693635710636474388) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 17114734831) (lf 131948911755271)) (node (node (lf 15637749927) (lf 1022399588314824718) (lf 15637749927) (lf 15637749927)) (node (lf 12618104419007622332438) (lf 14899396630) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523800679) (lf 123151745122332))) (node (node (node (lf 1646727) (lf 1144026463994478636) (lf 1646727) (lf 1646727)) (node (lf 1540250) (lf 124809469689944) (lf 1540250) (lf 1540250)) (node (lf 123709622460577) (lf 120958090723376) (lf 123709622460577) (lf 123709622460577)) (lf 3440941)) (node (node (lf 14161191059) (lf 9298194940028278063156) (lf 14161191059) (lf 14161191059)) (node (lf 13490512069) (lf 990873291411587086) (lf 13490512069) (lf 13490512069)) (lf 9150666052579048063144) (lf 3506535)) (node (node (lf 4228128783) (lf 8855473100950141190230) (lf 4228128783) (lf 4228128783)) (node (lf 1712209) (lf 6936804515414115024916) (lf 1712209) (lf 1712209)) (lf 132507191877809) (lf 918833288956182580)) (node (node (lf 11879637135) (lf 1022435872601735188) (lf 11879637135) (lf 11879637135)) (node (lf 9076798002144061472918) (lf 846761396502233114) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13872496543863466033208) (lf 1144013269854748700))) (node (node (node (lf 10403029131) (lf 1026943867054456876) (lf 10403029131) (lf 10403029131)) (node (lf 12416589985) (lf 675616914080448524) (lf 12416589985) (lf 12416589985)) (node (lf 130307766132933) (lf 122058407657532) (lf 130307766132933) (lf 130307766132933)) (lf 3260741)) (node (node (lf 1237015) (lf 1135019264605585484) (lf 1237015) (lf 1237015)) (node (lf 13758980235) (lf 6493974567954688507918) (lf 13758980235) (lf 13758980235)) (lf 1941731) (lf 3252619)) (node (node (lf 12013838499) (lf 9372081019704308629600) (lf 12013838499) (lf 12013838499)) (node (lf 123709085573265) (lf 990899680093700116) (lf 123709085573265) (lf 123709085573265)) (lf 2007251) (lf 1144026464464650316)) (node (node (lf 1466419) (lf 1022425977399590938) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 122060555894810) (lf 123709622509769) (lf 123709622509769)) (lf 208915598770236) (lf 117653516222492))))) (node (node (node (node (node (lf 90119) (lf 136347495596060) (lf 90119) (lf 90119)) (node (lf 1482805) (lf 15234973722) (lf 1482805) (lf 1482805)) (node (lf 136904298930377) (lf 7674638256163890004000) (lf 136904298930377) (lf 136904298930377)) (lf 139104597409980)) (node (node (lf 1155085) (lf 1035953265466703916) (lf 1155085) (lf 1155085)) (node (lf 12349472928) (lf 990876589812301836) (lf 12349472928) (lf 12349472928)) (node (lf 8707908163813707907236) (lf 114361826410556) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375437)) (node (node (lf 117657878806662) (lf 9298122895628379537484) (lf 117657878806662) (lf 117657878806662)) (node (lf 42336231399437) (lf 7969714093854136991758) (lf 42336231399437) (lf 42336231399437)) (lf 130857723248842) (lf 3187075)) (node (node (lf 88253503491431971867082756) (lf 9298240003512342544486) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 132506252353737) (lf 990910675210141716) (lf 132506252353737) (lf 132506252353737)) (lf 1859795) (lf 125351037140999))) (node (node (node (lf 1597603) (lf 1035953265466703900) (lf 1597603) (lf 1597603)) (node (lf 134702591025317) (lf 1022431475763118118) (lf 134702591025317) (lf 134702591025317)) (node (lf 138553499295948) (lf 14899478560) (lf 138553499295948) (lf 138553499295948)) (lf 3449251)) (node (node (lf 1187857) (lf 9371864822732938641460) (lf 1187857) (lf 1187857)) (node (lf 8412634141899923931268) (lf 846753699920838668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 14899773508) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473751)) (node (node (lf 12416393365) (lf 9372026966613175435342) (lf 12416393365) (lf 12416393365)) (node (lf 121509793800333) (lf 108861181181966) (lf 121509793800333) (lf 121509793800333)) (lf 15906676941) (lf 98959536390151)) (node (node (lf 3825541159) (lf 1022418279878557708) (lf 3825541159) (lf 3825541159)) (node (lf 48933972369429) (lf 91269531746326) (lf 48933972369429) (lf 48933972369429)) (lf 16712114405) (lf 1144039658604183652))) (node (node (node (lf 1368199) (lf 963869282075574316) (lf 1368199) (lf 1368199)) (node (lf 3825639449) (lf 15235252284) (lf 3825639449) (lf 3825639449)) (node (lf 193520556769312) (lf 14765293604) (lf 193520556769312) (lf 193520556769312)) (lf 3277077)) (node (node (lf 11879456909) (lf 8412724202890844700724) (lf 11879456909) (lf 11879456909)) (node (lf 1646665) (lf 990910674673270796) (lf 1646665) (lf 1646665)) (lf 132506789404873) (lf 3490145)) (node (node (lf 33537319477261) (lf 1144039658134208596) (lf 33537319477261) (lf 33537319477261)) (node (lf 122609573945487) (lf 990879888884105236) (lf 122609573945487) (lf 122609573945487)) (lf 1958119) (lf 138546786828295)) (node (node (lf 15637815465) (lf 1022435872199081998) (lf 15637815465) (lf 15637815465)) (node (lf 135804653084887) (lf 990879889286758426) (lf 135804653084887) (lf 135804653084887)) (lf 974935) (lf 139646432804892))) (node (node (node (lf 1253521) (lf 125351037141036) (lf 1253521) (lf 1253521)) (node (lf 68723570810925) (lf 15571116136) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 7231970454783723536440) (lf 827491) (lf 827491)) (lf 3424565)) (node (node (lf 14161240211) (lf 9372062981116543303732) (lf 14161240211) (lf 14161240211)) (node (lf 14564270277) (lf 675618013592076302) (lf 14564270277) (lf 14564270277)) (lf 909421) (lf 3285391)) (node (node (lf 1288063580436119574) (lf 9372026971011221946454) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 62128917192781) (lf 999900282278576148) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367919587504) (lf 1080962875541815348)) (node (node (lf 15973351566) (lf 9932922900) (lf 15973351566) (lf 15973351566)) (node (lf 66526963769431) (lf 972862187813453850) (lf 66526963769431) (lf 66526963769431)) (lf 136904835801273) (lf 1026932871938015260)))) (node (node (node (node (lf 548883) (lf 1026938369496236060) (lf 548883) (lf 548883)) (node (lf 29140480991253) (lf 124809335013408) (lf 29140480991253) (lf 29140480991253)) (node (lf 1117015867454570648) (lf 990895282852429856) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2089087)) (node (node (lf 80999653353768227677749252) (lf 1144039658134208556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 13356277955) (lf 87970325725196) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 14899707964) (lf 57731273252903) (lf 57731273252903)) (lf 3440975)) (node (node (lf 5972893719) (lf 9372026965513663807564) (lf 5972893719) (lf 5972893719)) (node (lf 12249124497688531386380) (lf 90169483231246) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7584194637) (lf 3416479)) (node (node (lf 810740302977712260) (lf 9372081023002843512934) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8855446076609906966672) (lf 14765162516) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2007157) (lf 136347495596039))) (node (node (node (lf 303109) (lf 1144039658134208540) (lf 303109) (lf 303109)) (node (lf 9002857885867424645268) (lf 15235153968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140202833862871) (lf 7969840206738331500580) (lf 140202833862871) (lf 140202833862871)) (lf 3211529)) (node (node (lf 5435957263) (lf 963869282075836468) (lf 5435957263) (lf 5435957263)) (node (lf 1630279) (lf 936825693676224524) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 14899789894) (lf 57731273498665) (lf 57731273498665)) (lf 3227993)) (node (node (lf 14564139161) (lf 1080981565829988436) (lf 14564139161) (lf 14564139161)) (node (lf 8707800064226900869260) (lf 14765113358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211047) (lf 8926167068)) (node (node (lf 7046766629) (lf 1022431474018287628) (lf 7046766629) (lf 7046766629)) (node (lf 12544308436063486623764) (lf 103364159832086) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16443547829) (lf 1144050653720461432))) (node (node (node (lf 335897) (lf 1116991671687872556) (lf 335897) (lf 335897)) (node (lf 136901614280873) (lf 1044959921408114758) (lf 136901614280873) (lf 136901614280873)) (node (lf 123710025212065) (lf 101166210285606) (lf 123710025212065) (lf 123710025212065)) (lf 3359007)) (node (node (lf 14027202705) (lf 9371954894725486215220) (lf 14027202705) (lf 14027202705)) (node (lf 7047028807) (lf 14899314700) (lf 7047028807) (lf 7047028807)) (lf 136905372803301) (lf 3424613)) (node (node (lf 10478020865789331144716) (lf 1135039055815114836) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 131406606491791) (lf 7231862348601457147924) (lf 131406606491791) (lf 131406606491791)) (lf 1974385) (lf 8926167084)) (node (node (lf 33538124898317) (lf 1022405086275698708) (lf 33538124898317) (lf 33538124898317)) (node (lf 122609976631447) (lf 7305703371390492999706) (lf 122609976631447) (lf 122609976631447)) (lf 17114783975) (lf 963869282075574300))) (node (node (node (lf 1646745) (lf 139646433132588) (lf 1646745) (lf 1646745)) (node (lf 2072765) (lf 78074720927756) (lf 2072765) (lf 2072765)) (node (lf 1859779) (lf 7674737348549831868472) (lf 1859779) (lf 1859779)) (lf 3211577)) (node (node (lf 83417800140907063963435012) (lf 8855365009061525962828) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15638143177) (lf 6493947546356924235790) (lf 15638143177) (lf 15638143177)) (lf 909411) (lf 3457393)) (node (node (lf 6509830173) (lf 8855464099248444571744) (lf 6509830173) (lf 6509830173)) (node (lf 101553901283135817486237712) (lf 999902481301864468) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 974965) (lf 1116991672695062580)) (node (node (lf 62125695672337) (lf 1022425977131155478) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287332377) (lf 990899680496353306) (lf 53332287332377) (lf 53332287332377)) (lf 9187586568371679461560) (lf 1135019264605519900)))) (node (node (node (node (lf 1335429) (lf 1135024762163740700) (lf 1335429) (lf 1335429)) (node (lf 33538661720085) (lf 1022413883442593828) (lf 33538661720085) (lf 33538661720085)) (node (lf 23220338762) (lf 120957016981536) (lf 23220338762) (lf 23220338762)) (lf 1720444884563640382)) (node (node (lf 918813498284261508) (lf 1144050653250650156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8338874188302428700867) (lf 999889286625263628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 14899970110) (lf 131407277777063) (lf 131407277777063)) (lf 3244369)) (node (node (lf 3825475609) (lf 1026933971449708622) (lf 3825475609) (lf 3825475609)) (node (lf 121510062301387) (lf 101164599672846) (lf 121510062301387) (lf 121510062301387)) (lf 7315693613) (lf 3359103)) (node (node (lf 1026919682362613892) (lf 9372081032898448162936) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5704933443) (lf 84672461881366) (lf 5704933443) (lf 5704933443)) (lf 8121131061) (lf 139646433132551))) (node (node (node (lf 1351813) (lf 1144040757645852700) (lf 1351813) (lf 1351813)) (node (lf 4228276263) (lf 1022431476971077688) (lf 4228276263) (lf 4228276263)) (node (lf 123160269340878) (lf 122056797044772) (lf 123160269340878) (lf 123160269340878)) (lf 3326217)) (node (node (lf 3288604689) (lf 1080962874132299828) (lf 3288604689) (lf 3288604689)) (node (lf 127007486189767) (lf 9395748876) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738601) (lf 14765719640) (lf 66527500738601) (lf 66527500738601)) (lf 3359067)) (node (node (lf 18143888236565) (lf 1035951066443415636) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535523106831) (lf 82473304375316) (lf 44535523106831) (lf 44535523106831)) (lf 7449927759) (lf 125353386082332)) (node (node (lf 11342766245) (lf 1044959917515800588) (lf 11342766245) (lf 11342766245)) (node (lf 48934106488855) (lf 118757322850326) (lf 48934106488855) (lf 48934106488855)) (lf 8121147495) (lf 112155286667292))) (node (node (node (lf 1187975) (lf 963882476215304236) (lf 1187975) (lf 1187975)) (node (lf 12685041819) (lf 124809469624400) (lf 12685041819) (lf 12685041819)) (node (lf 123709890961617) (lf 14765309990) (lf 123709890961617) (lf 123709890961617)) (lf 3195173)) (node (node (lf 10134659219) (lf 9371972909123995729972) (lf 10134659219) (lf 10134659219)) (node (lf 5973352521) (lf 6493920524759159963662) (lf 5973352521) (lf 5973352521)) (lf 136905372803273) (lf 3408231)) (node (node (lf 4228128795) (lf 1144052852273938516) (lf 4228128795) (lf 4228128795)) (node (lf 8781650092566125297806) (lf 90169885884436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13577312605488510992432) (lf 138547391594540)) (node (node (lf 90671650296583557193433100) (lf 1022420479438716948) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8191327264458147414166) (lf 7674674281662374150170) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66527500640313) (lf 1080962874132037660))) (node (node (node (lf 1006739467) (lf 1117010363385823276) (lf 1006739467) (lf 1006739467)) (node (lf 12685090993) (lf 990873291277369356) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076773038304280644) (lf 14765457464) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178821)) (node (node (lf 810731505810817156) (lf 1035940071327039564) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 647243) (lf 990876589946519566) (lf 647243) (lf 647243)) (lf 614443) (lf 3424627)) (node (node (lf 123156108083344) (lf 9372026976508780085344) (lf 123156108083344) (lf 123156108083344)) (node (lf 114912858316945) (lf 120956211675156) (lf 114912858316945) (lf 114912858316945)) (lf 13651122103079349665842) (lf 1117004866700378188)) (node (node (lf 1974449) (lf 1022405086678351898) (lf 1974449) (lf 1974449)) (node (lf 103972048106303450790821912) (lf 114359544709146) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 208915598835820) (lf 1117005965339246620)))) (node (node (node (node (lf 1335435) (lf 1080987063388209180) (lf 1335435) (lf 1335435)) (node (lf 103915996995749) (lf 1044959919126413348) (lf 103915996995749) (lf 103915996995749)) (node (lf 139103322218701) (lf 114359947362336) (lf 139103322218701) (lf 139103322218701)) (lf 17114710238)) (node (node (lf 9961593089371192508422) (lf 8265060178308352278580) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97926090784102505085681668) (lf 990888684440387596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 7674737355146901635140) (lf 135805189808295) (lf 135805189808295)) (lf 3490133)) (node (node (lf 10805780631) (lf 1144027563506171982) (lf 10805780631) (lf 10805780631)) (node (lf 130306155323589) (lf 122055320649742) (lf 130306155323589) (lf 130306155323589)) (lf 16175177957) (lf 3473791)) (node (node (lf 1035920284480454790) (lf 1022401787203895308) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430134467) (lf 999887088273063958) (lf 14430134467) (lf 14430134467)) (lf 7852564565) (lf 1035953267547095140))) (node (node (node (lf 319495) (lf 1135043453861691420) (lf 319495) (lf 319495)) (node (lf 11437512781245633052694) (lf 1044959920468590648) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 139652943757518) (lf 7674737337554715590692) (lf 139652943757518) (lf 139652943757518)) (lf 3293453)) (node (node (lf 10805715087) (lf 8855401024664405458996) (lf 10805715087) (lf 10805715087)) (node (lf 127008023109831) (lf 990900779068473356) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404901) (lf 15571058792) (lf 132506789404901) (lf 132506789404901)) (lf 3490139)) (node (node (lf 33537051025429) (lf 1144037459110920276) (lf 33537051025429) (lf 33537051025429)) (node (lf 122609573945547) (lf 990876590349172756) (lf 122609573945547) (lf 122609573945547)) (lf 16175194319) (lf 136348368306204)) (node (node (lf 11879653541) (lf 1022401787338113038) (lf 11879653541) (lf 11879653541)) (node (lf 122610110882003) (lf 127553416003606) (lf 122610110882003) (lf 122610110882003)) (lf 8523800663) (lf 125351036813340))) (node (node (node (lf 1187973) (lf 1026933971449659436) (lf 1187973) (lf 1187973)) (node (lf 12617924762) (lf 1044959922616074328) (lf 12617924762) (lf 12617924762)) (node (lf 8302034753247350751392) (lf 11811668016) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457325)) (node (node (lf 10403111059) (lf 9150666023434607001652) (lf 10403111059) (lf 10403111059)) (node (lf 14027399367) (lf 81373390077966) (lf 14027399367) (lf 14027399367)) (lf 8855486620552901755048) (lf 3309929)) (node (node (lf 1812127759) (lf 9150621006130030886998) (lf 1812127759) (lf 1812127759)) (node (lf 53331750412365) (lf 828743699457835028) (lf 53331750412365) (lf 53331750412365)) (lf 132507057856721) (lf 98964972666932)) (node (node (lf 16040468623) (lf 120956211978260) (lf 16040468623) (lf 16040468623)) (node (lf 9076798001593970114710) (lf 990895282449776666) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13872496543862660726840) (lf 927853678659469340))) (node (node (node (lf 13624254603) (lf 1080987063388209196) (lf 13624254603) (lf 13624254603)) (node (lf 103366442483872) (lf 990874390789013516) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108474179749) (lf 12616974396) (lf 128108474179749) (lf 128108474179749)) (lf 3342661)) (node (node (lf 712727) (lf 1144026463994544204) (lf 712727) (lf 712727)) (node (lf 13893198019) (lf 6936696425724523053070) (lf 13893198019) (lf 13893198019)) (lf 1941707) (lf 3375481)) (node (node (lf 12013854883) (lf 9372026978707803340900) (lf 12013854883) (lf 12013854883)) (node (lf 132505178595473) (lf 107762072190996) (lf 132505178595473) (lf 132505178595473)) (lf 2007219) (lf 113255335444487)) (node (node (lf 434227) (lf 1022431474957811738) (lf 434227) (lf 434227)) (node (lf 136904298930391) (lf 14765211674) (lf 136904298930391) (lf 136904298930391)) (lf 1711436585663037500) (lf 123151745450012))))) (node (node (node (node (node (lf 155659) (lf 138546787287068) (lf 155659) (lf 155659)) (node (lf 31339638579237) (lf 1022413883174158368) (lf 31339638579237) (lf 31339638579237)) (node (lf 136904298930329) (lf 96767761055776) (lf 136904298930329) (lf 136904298930329)) (lf 139104597278908)) (node (node (lf 42333143932939) (lf 1080989262411497516) (lf 42333143932939) (lf 42333143932939)) (node (lf 103366442483872) (lf 84671790792716) (lf 103366442483872) (lf 103366442483872)) (node (lf 9003056068993060733092) (lf 118759872987196) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440973)) (node (node (lf 1253401) (lf 9371909871923351961676) (lf 1253401) (lf 1253401)) (node (lf 44535388872717) (lf 990879888481452046) (lf 44535388872717) (lf 44535388872717)) (lf 1941613) (lf 3219847)) (node (node (lf 88255274414891845003001860) (lf 9372026979807314968678) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 132506252353681) (lf 118757188632596) (lf 132506252353681) (lf 132506252353681)) (lf 1859763) (lf 126450682986503))) (node (node (node (lf 7158066364012550996100) (lf 1080989262411497500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936804533563976614036) (lf 1044959919260631078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16913244364) (lf 127554087092256) (lf 16913244364) (lf 16913244364)) (lf 3514795)) (node (node (lf 1140973581) (lf 8855364995867386429492) (lf 1140973581) (lf 1140973581)) (node (lf 1026930679425286276) (lf 990895281510252556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 990910678565584966) (lf 1908841) (lf 1908841)) (lf 3490135)) (node (node (lf 14563877013) (lf 9372062995410194464846) (lf 14563877013) (lf 14563877013)) (node (lf 130306960629901) (lf 114358739402766) (lf 130306960629901) (lf 130306960629901)) (lf 16980484301) (lf 112159112134684)) (node (node (lf 7046766631) (lf 1022420478901846028) (lf 7046766631) (lf 7046766631)) (node (lf 48933972254741) (lf 96767089967126) (lf 48933972254741) (lf 48933972254741)) (lf 16712114357) (lf 1144039658738401380))) (node (node (node (lf 1630343) (lf 1008905279020367916) (lf 1630343) (lf 1630343)) (node (lf 8120639541) (lf 15235317828) (lf 8120639541) (lf 8120639541)) (node (lf 193520556703776) (lf 14899511332) (lf 193520556703776) (lf 193520556703776)) (lf 3293461)) (node (node (lf 14026940557) (lf 8855446060660679245876) (lf 14026940557) (lf 14026940557)) (node (lf 4899528773) (lf 118756651761676) (lf 4899528773) (lf 4899528773)) (lf 132506789404841) (lf 3514795)) (node (node (lf 33537050976269) (lf 1080990361923141716) (lf 33537050976269) (lf 33537050976269)) (node (lf 122609439695047) (lf 999887088138846228) (lf 122609439695047) (lf 122609439695047)) (lf 17114718415) (lf 139646903238684)) (node (node (lf 15637881001) (lf 1044959917650018318) (lf 15637881001) (lf 15637881001)) (node (lf 122610110881943) (lf 999887088541499418) (lf 122610110881943) (lf 122610110881943)) (lf 17114800375) (lf 918833285130780700))) (node (node (node (lf 1384593) (lf 131948912214060) (lf 1384593) (lf 1384593)) (node (lf 68723570810909) (lf 6493893502061884063756) (lf 68723570810909) (lf 68723570810909)) (node (lf 843875) (lf 103366441533496) (lf 843875) (lf 843875)) (lf 3473717)) (node (node (lf 1220629) (lf 9372080995515052818484) (lf 1220629) (lf 1220629)) (node (lf 15638012101) (lf 990874390923231246) (lf 15638012101) (lf 15638012101)) (lf 893027) (lf 3375473)) (node (node (lf 1288063580436119566) (lf 9298276023513268551766) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 62127843418129) (lf 101165002326036) (lf 62127843418129) (lf 62127843418129)) (lf 1085498367919390896) (lf 1116991671687872517)) (node (node (lf 15973269646) (lf 15234924564) (lf 15973269646) (lf 15973269646)) (node (lf 66526426882121) (lf 120956614328346) (lf 66526426882121) (lf 66526426882121)) (lf 1121531563521933528) (lf 1035940071326973980)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035945568885194780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286629) (lf 124809469231136) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117012018962432152) (lf 999902482107170848) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 210015244697710)) (node (node (lf 81000833945388945089052676) (lf 1117019159478976556) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 13624713411) (lf 6936714439023520940044) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 127555966140476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457359)) (node (node (lf 2214797333) (lf 9372062994310682837068) (lf 2214797333) (lf 2214797333)) (node (lf 12249124496039062568972) (lf 91268994875406) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7584194605) (lf 3441021)) (node (node (lf 1026913085091496068) (lf 9298276037806919712880) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8855446076609906933904) (lf 14899380244) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8389599349) (lf 138547391594580))) (node (node (node (lf 565253) (lf 1080990361923141660) (lf 565253) (lf 565253)) (node (lf 4228325415) (lf 846777891659677752) (lf 4228325415) (lf 4228325415)) (node (lf 140202833862863) (lf 999902482375606308) (lf 140202833862863) (lf 140202833862863)) (lf 3227913)) (node (node (lf 2214731789) (lf 1008905279020630068) (lf 2214731789) (lf 2214731789)) (node (lf 56630687948871) (lf 972854491232059404) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 14765654096) (lf 66528037642343) (lf 66528037642343)) (lf 3277145)) (node (node (lf 1269787) (lf 1135024762163740756) (lf 1269787) (lf 1269787)) (node (lf 8707854109071898132620) (lf 14899331086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523751535) (lf 9060384796)) (node (node (lf 3825606697) (lf 1022435872064864268) (lf 3825606697) (lf 3825606697)) (node (lf 12544308434414017740820) (lf 10066837526) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1135043461982748852) (lf 1144052852743716988))) (node (node (node (lf 598041) (lf 1135006070465789996) (lf 598041) (lf 598041)) (node (lf 16711622825) (lf 15235334214) (lf 16711622825) (lf 16711622825)) (node (lf 123710025179345) (lf 103365233573926) (lf 123710025179345) (lf 123710025179345)) (lf 3490079)) (node (node (lf 1204243) (lf 8855464075059188760628) (lf 1204243) (lf 1204243)) (node (lf 5436416069) (lf 127552744914956) (lf 5436416069) (lf 5436416069)) (lf 132506789388489) (lf 3457381)) (node (node (lf 10478020867438799912972) (lf 1144046255204073556) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8781650092566125297862) (lf 7969732111551181389844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129722695761) (lf 5637505031)) (node (node (lf 26941055082509) (lf 1022413882368851988) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976533143) (lf 7674638252865355120666) (lf 122609976533143) (lf 122609976533143)) (lf 17114783959) (lf 1008905279020367900))) (node (node (node (lf 1646761) (lf 1026938369496236076) (lf 1646761) (lf 1646761)) (node (lf 16980091061) (lf 6789068428839538032652) (lf 16980091061) (lf 16980091061)) (node (lf 1859747) (lf 114361557975096) (lf 1859747) (lf 1859747)) (lf 3277113)) (node (node (lf 83418980732527781374738436) (lf 963882476215369804) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1663051) (lf 693632412101591054) (lf 1663051) (lf 1663051)) (lf 909387) (lf 3482023)) (node (node (lf 10625756950164750401552) (lf 9371972933313251541088) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 101553901350691461164236816) (lf 103364025614356) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 958547) (lf 1135006071070359604)) (node (node (lf 1369155862660448272) (lf 1022431474689376278) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 66526963769417) (lf 7674737332057157451802) (lf 66526963769417) (lf 66526963769417)) (lf 1121531562716496056) (lf 1144026463994478620)))) (node (node (node (node (lf 1138823) (lf 1144031961552699420) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337380) (lf 1022418281489170468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 23220338714) (lf 122056528609312) (lf 23220338714) (lf 23220338714)) (lf 140204243271902)) (node (node (lf 112159649513604) (lf 1144052852273938476) (lf 112159649513604) (lf 112159649513604)) (node (lf 1613893) (lf 90169349013516) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 1802302) (lf 135805324288167) (lf 135805324288167)) (lf 3342673)) (node (node (lf 5972959257) (lf 1080977167783460942) (lf 5972959257) (lf 5972959257)) (node (lf 121509793849541) (lf 999902480899211278) (lf 121509793849541) (lf 121509793849541)) (lf 8389501005) (lf 3383707)) (node (node (lf 1368103) (lf 1022395190134030348) (lf 1368103) (lf 1368103)) (node (lf 5704933395) (lf 6936696430122569564182) (lf 5704933395) (lf 5704933395)) (lf 8389566565) (lf 1026938369496236039))) (node (node (node (lf 1613957) (lf 1117024657037197340) (lf 1613957) (lf 1613957)) (node (lf 4228177943) (lf 1022435875017654328) (lf 4228177943) (lf 4228177943)) (node (lf 139653010940118) (lf 11006361636) (lf 139653010940118) (lf 139653010940118)) (lf 3195149)) (node (node (lf 5436088337) (lf 1116991671688134708) (lf 5436088337) (lf 5436088337)) (node (lf 118211393151171) (lf 990899679556829196) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751456828358694338600) (lf 14899937368) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391835)) (node (node (lf 18143888236557) (lf 1080987063388209236) (lf 18143888236557) (lf 18143888236557)) (node (lf 12322920481182758551622) (lf 5903651739295679725588) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8523735119) (lf 126452897726492)) (node (node (lf 11879653543) (lf 15234859020) (lf 11879653543) (lf 11879653543)) (node (lf 12618104419557713788998) (lf 122060555862038) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8121147479) (lf 5637505052))) (node (node (node (lf 1253511) (lf 1026932871938015276) (lf 1253511) (lf 1253511)) (node (lf 1540274) (lf 1044959922079203408) (lf 1540274) (lf 1540274)) (node (lf 123709890961569) (lf 101166881374256) (lf 123709890961569) (lf 123709890961569)) (lf 3260709)) (node (node (lf 10403094675) (lf 8855473082258443518004) (lf 10403094675) (lf 10403094675)) (node (lf 7047094345) (lf 6789068429939049660430) (lf 7047094345) (lf 7047094345)) (lf 136905372803241) (lf 3424615)) (node (node (lf 2214780943) (lf 9150593984532266614870) (lf 2214780943) (lf 2214780943)) (node (lf 8781650092566125265038) (lf 792714902438805524) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13577312605488510795824) (lf 139646903238700)) (node (node (lf 90673421238057828838834188) (lf 1022425976996937748) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076798002144061571222) (lf 990893083426488346) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872496543863466164312) (lf 1116991671687872540))) (node (node (node (lf 1812045835) (lf 1135024762163740716) (lf 1812045835) (lf 1812045835)) (node (lf 12685090977) (lf 999880490532110348) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076773038304280612) (lf 14899675192) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195205)) (node (node (lf 98966046916740) (lf 1080976068271833164) (lf 98966046916740) (lf 98966046916740)) (node (lf 614467) (lf 999883789201260558) (lf 614467) (lf 614467)) (lf 13355938164704931299370) (lf 3473779)) (node (node (lf 2617548835) (lf 9298276029010826690656) (lf 2617548835) (lf 2617548835)) (node (lf 123709085573321) (lf 122055723302932) (lf 123709085573321) (lf 123709085573321)) (lf 2023669) (lf 1135019265209892940)) (node (node (lf 16174686377) (lf 1022418280818081818) (lf 16174686377) (lf 16174686377)) (node (lf 103972048137830297584074776) (lf 990910675612794906) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1711436585663037500) (lf 1135020364117164060)))) (node (node (node (node (lf 1597579) (lf 1117015860944044060) (lf 1597579) (lf 1597579)) (node (lf 103916265447589) (lf 11006664740) (lf 103916265447589) (lf 103916265447589)) (node (lf 138553499295948) (lf 118757993938976) (lf 138553499295948) (lf 138553499295948)) (lf 140204243271902)) (node (node (lf 13892722831) (lf 8855355988668131672116) (lf 13892722831) (lf 13892722831)) (node (lf 97926681115941660810297348) (lf 828739301411323916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 990900782826569796) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359063)) (node (node (lf 12416393367) (lf 9150593980134220103758) (lf 12416393367) (lf 12416393367)) (node (lf 130306960662733) (lf 9529966606) (lf 130306960662733) (lf 130306960662733)) (lf 16980517101) (lf 3506559)) (node (node (lf 1384489) (lf 1022405085738827788) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 87970996813846) (lf 14430134419) (lf 14430134419)) (lf 7852564533) (lf 1117018060839911524))) (node (node (node (lf 581639) (lf 1144050653250650140) (lf 581639) (lf 581639)) (node (lf 11437512784544167936022) (lf 15235219512) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1843297) (lf 999917875538624548) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 11879456911) (lf 9150548929844295155764) (lf 11879456911) (lf 11879456911)) (node (lf 8486430125394151096454) (lf 108861046964236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 15571075176) (lf 136904835916005) (lf 136904835916005)) (lf 3318163)) (node (node (lf 33537051025421) (lf 1080989262411497556) (lf 33537051025421) (lf 33537051025421)) (node (lf 114912858300559) (lf 84672327663636) (lf 114912858300559) (lf 114912858300559)) (lf 1974511) (lf 136347495137287)) (node (node (lf 12416524453) (lf 1022405085873045518) (lf 12416524453) (lf 12416524453)) (node (lf 119311441748167) (lf 720660606935629850) (lf 119311441748167) (lf 119311441748167)) (lf 1040503) (lf 131948911886364))) (node (node (node (lf 1253509) (lf 1080977167783411756) (lf 1253509) (lf 1253509)) (node (lf 1458330) (lf 15235481688) (lf 1458330) (lf 1458330)) (node (lf 1013431976714764448) (lf 118759067680816) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260721)) (node (node (lf 12013723795) (lf 9298239976024551850036) (lf 12013723795) (lf 12013723795)) (node (lf 14564270279) (lf 5682272792713718054926) (lf 14564270279) (lf 14564270279)) (lf 9150634525732254580904) (lf 3342697)) (node (node (lf 4228079639) (lf 9298194958719975735382) (lf 4228079639) (lf 4228079639)) (node (lf 62127843434573) (lf 7231952420594004721684) (lf 62127843434573) (lf 62127843434573)) (lf 132507057660081) (lf 1026919680013271092)) (node (node (lf 16040386703) (lf 124809334915092) (lf 16040386703) (lf 16040386703)) (node (lf 1777753) (lf 103364428267546) (lf 1777753) (lf 1777753)) (lf 136905775325369) (lf 112155823800348))) (node (node (node (lf 10403045515) (lf 1117015860944044076) (lf 10403045515) (lf 10403045515)) (node (lf 12617973936) (lf 82472767504396) (lf 12617973936) (lf 12617973936)) (node (lf 134705543946405) (lf 8560172059089269456956) (lf 134705543946405) (lf 134705543946405)) (lf 3162439)) (node (node (lf 83573018345606) (lf 8412679180088710447180) (lf 83573018345606) (lf 83573018345606)) (node (lf 13893197963) (lf 720654009865863182) (lf 13893197963) (lf 13893197963)) (lf 1958115) (lf 3408249)) (node (node (lf 1351717) (lf 9298276031209849946212) (lf 1351717) (lf 1351717)) (node (lf 132506252353741) (lf 7674737328758622568468) (lf 132506252353741) (lf 132506252353741)) (lf 2023651) (lf 1135020364721520718)) (node (node (lf 1482931) (lf 1022435873004388378) (lf 1482931) (lf 1482931)) (node (lf 123709622509721) (lf 14899429402) (lf 123709622509721) (lf 123709622509721)) (lf 139104664527069) (lf 125351037141020))))) (node (node (node (node (node (lf 286731) (lf 139646433132572) (lf 286731) (lf 286731)) (node (lf 33538661834789) (lf 1022420480244023328) (lf 33538661834789) (lf 33538661834789)) (node (lf 1117015867454570696) (lf 101165807632416) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104060407996)) (node (node (lf 42333143965709) (lf 1117018059967332396) (lf 42333143965709) (lf 42333143965709)) (node (lf 1597507) (lf 720652910354235404) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 122060556173372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457357)) (node (node (lf 1677910037) (lf 9371954907919625748556) (lf 1677910037) (lf 1677910037)) (node (lf 12249124497688531386436) (lf 999887087736193038) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7584194661) (lf 3375485)) (node (node (lf 88255274414894044026257412) (lf 9298276032309361573990) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8855446076609906966728) (lf 122060555845652) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1728691) (lf 131950321729620))) (node (node (node (lf 106501) (lf 1117018059967332380) (lf 106501) (lf 106501)) (node (lf 9002857885867424759972) (lf 15235072038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138553499295948) (lf 7231952429390097743908) (lf 138553499295948) (lf 138553499295948)) (lf 3383707)) (node (node (lf 2214731791) (lf 9150512901047276126260) (lf 2214731791) (lf 2214731791)) (node (lf 1026932878448541828) (lf 999902480764993548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243941) (lf 122060556255302) (lf 62129454243941) (lf 62129454243941)) (lf 3178841)) (node (node (lf 12416458905) (lf 9372081009808703979598) (lf 12416458905) (lf 12416458905)) (node (lf 8707854109071898132676) (lf 118756785979406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135039063399366860) (lf 112159246352412)) (node (node (lf 3288670245) (lf 124803965501452) (lf 3288670245) (lf 3288670245)) (node (lf 12544308436063486623812) (lf 990893083158052886) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16980549861) (lf 1135039056419192944))) (node (node (node (lf 335889) (lf 1026919677798285356) (lf 335889) (lf 335889)) (node (lf 11511308765289616048152) (lf 1022431477910601798) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025212121) (lf 127554355527716) (lf 123710025212121) (lf 123710025212121)) (lf 3375389)) (node (node (lf 11879587985) (lf 9150593965840568942644) (lf 11879587985) (lf 11879587985)) (node (lf 5436416071) (lf 122060555780108) (lf 5436416071) (lf 5436416071)) (lf 136904835915977) (lf 3375461)) (node (node (lf 10478020867438799962132) (lf 1144040757645852756) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 122609439694991) (lf 87970862596116) (lf 122609439694991) (lf 122609439694991)) (lf 2089199) (lf 98964972404780)) (node (node (lf 26941055131685) (lf 15234875406) (lf 26941055131685) (lf 26941055131685)) (node (lf 135804250415303) (lf 87971265249306) (lf 135804250415303) (lf 135804250415303)) (lf 16712130791) (lf 927840484519739420))) (node (node (node (lf 1646737) (lf 136347495596076) (lf 1646737) (lf 1646737)) (node (lf 68723570745373) (lf 7674485122781442850828) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876195) (lf 120958627594296) (lf 1876195) (lf 1876195)) (lf 3408183)) (node (node (lf 46731190542357) (lf 927853679062138956) (lf 46731190542357) (lf 46731190542357)) (node (lf 14564335817) (lf 999881590177972238) (lf 14564335817) (lf 14564335817)) (lf 893003) (lf 3408241)) (node (node (lf 1318945) (lf 9372062999808240975958) (lf 1318945) (lf 1318945)) (node (lf 62128917192721) (lf 846758097967349780) (lf 62128917192721) (lf 62128917192721)) (lf 1085498367650955440) (lf 1116991672560844852)) (node (node (lf 1450033) (lf 1022401787874983958) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 122056125956122) (lf 66526426882073) (lf 66526426882073)) (lf 1121531563521933496) (lf 1080976068271767580)))) (node (node (node (node (lf 1138821) (lf 1080981565829988380) (lf 1138821) (lf 1138821)) (node (lf 33538930286613) (lf 15235022880) (lf 33538930286613) (lf 33538930286613)) (node (lf 9150593986187843141784) (lf 103364830920736) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1720444884563640382)) (node (node (lf 81000834017453136398098436) (lf 1117024657037197356) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 14161584323) (lf 7231862344203410636812) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 13959299134) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490127)) (node (node (lf 3825410069) (lf 9372081008709192351820) (lf 3825410069) (lf 3825410069)) (node (lf 12249124497688531337228) (lf 7674638246268285353998) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8389501029) (lf 3473789)) (node (node (lf 8412526037914533249156) (lf 9372063014101892137072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8855446076609772716176) (lf 693636810148102166) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8121131109) (lf 139646433132549))) (node (node (node (lf 1155205) (lf 1117019159478976540) (lf 1155205) (lf 1155205)) (node (lf 4228325399) (lf 882806688678707256) (lf 4228325399) (lf 4228325399)) (node (lf 140202699579599) (lf 103365099356196) (lf 140202699579599) (lf 140202699579599)) (lf 3260681)) (node (node (lf 3288473613) (lf 1026919677798547508) (lf 3288473613) (lf 3288473613)) (node (lf 98530627489893313900199942) (lf 120955674804236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 14899871824) (lf 66527500754985) (lf 66527500754985)) (lf 3293529)) (node (node (lf 237595) (lf 1144031961552699476) (lf 237595) (lf 237595)) (node (lf 8707854109071898083468) (lf 127552879132686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584211023) (lf 117656804573212)) (node (node (lf 7046832169) (lf 124809334849548) (lf 7046832169) (lf 7046832169)) (node (lf 12544308436063486509076) (lf 990900779739562006) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2023543) (lf 1144052852273938439))) (node (node (node (lf 598057) (lf 1144013269854748716) (lf 598057) (lf 598057)) (node (lf 16711622809) (lf 1022435876628267088) (lf 16711622809) (lf 16711622809)) (node (lf 123710025179297) (lf 11140579366) (lf 123710025179297) (lf 123710025179297)) (lf 3211553)) (node (node (lf 1543675923) (lf 9150611980239078457396) (lf 1543675923) (lf 1543675923)) (node (lf 5973286981) (lf 5682263785514463297550) (lf 5973286981) (lf 5973286981)) (lf 136904835899593) (lf 3506533)) (node (node (lf 2214813719) (lf 1135043453861691476) (lf 2214813719) (lf 2214813719)) (node (lf 8191291231262545068174) (lf 990882087907393556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129454063665) (lf 125353251864620)) (node (node (lf 33538393350157) (lf 1022418280415428628) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804653068439) (lf 990888685379911706) (lf 135804653068439) (lf 135804653068439)) (lf 16577781975) (lf 1026919677798285340))) (node (node (node (lf 7379454317793767374980) (lf 1035945568885194796) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16980091061) (lf 666609714825691148) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 118759604551736) (lf 1876069) (lf 1876069)) (lf 3309881)) (node (node (lf 810731505810817156) (lf 1008918473160163404) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5302231115) (lf 7231817309306648477710) (lf 5302231115) (lf 5302231115)) (lf 909355) (lf 3359091)) (node (node (lf 15100813465) (lf 9150621011627589025888) (lf 15100813465) (lf 15100813465)) (node (lf 123709085573325) (lf 936830091722735636) (lf 123709085573325) (lf 123709085573325)) (lf 974931) (lf 1144013270325116980)) (node (node (lf 1450153) (lf 1022435872735952918) (lf 1450153) (lf 1450153)) (node (lf 66526963769369) (lf 990900780007997466) (lf 66526963769369) (lf 66526963769369)) (lf 1121530463204868280) (lf 113255335444508)))) (node (node (node (node (lf 1204359) (lf 1026943867054456860) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337364) (lf 1022431475628900388) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 23220273178) (lf 10737926176) (lf 23220273178) (lf 23220273178)) (lf 17114775790)) (node (node (lf 112159850864772) (lf 918833285667848244) (lf 112159850864772) (lf 112159850864772)) (node (lf 55531042054213) (lf 990883186882166796) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 1818686) (lf 128108608413863) (lf 128108608413863)) (lf 3424597)) (node (node (lf 5973155865) (lf 1117005965339295822) (lf 5973155865) (lf 5973155865)) (node (lf 121509793849485) (lf 103363622961166) (lf 121509793849485) (lf 121509793849485)) (lf 8389500973) (lf 3408255)) (node (node (lf 15503532199) (lf 1022398488668962828) (lf 15503532199) (lf 15503532199)) (node (lf 712787) (lf 720658407912374294) (lf 712787) (lf 712787)) (lf 8389566549) (lf 1117010363385823237))) (node (node (node (lf 122887) (lf 1135039055815114780) (lf 122887) (lf 122887)) (node (lf 11437512784544570687526) (lf 120958627897400) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 139653010940110) (lf 990899681167441956) (lf 139653010940110) (lf 139653010940110)) (lf 3244301)) (node (node (lf 5436219409) (lf 1135006070466052148) (lf 5436219409) (lf 5436219409)) (node (lf 127007486173379) (lf 8560172032700990390284) (lf 127007486173379) (lf 127007486173379)) (node (lf 108807751488355205487591464) (lf 127558248792168) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440987)) (node (node (lf 33537319477275) (lf 1117015860944044116) (lf 33537319477275) (lf 33537319477275)) (node (lf 12322920481182758551566) (lf 6789095454835348815892) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16175194343) (lf 131948911755269)) (node (node (lf 12416524455) (lf 1022398488803180558) (lf 12416524455) (lf 12416524455)) (node (lf 12618104419557713788950) (lf 14765178902) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 991351) (lf 117653515894812))) (node (node (node (lf 1384583) (lf 1080976068271767596) (lf 1384583) (lf 1384583)) (node (lf 12617924762) (lf 15235416144) (lf 12617924762) (lf 12617924762)) (node (lf 123709890896033) (lf 103365904662576) (lf 123709890896033) (lf 123709890896033)) (lf 3309861)) (node (node (lf 12013707411) (lf 9150620987438333214772) (lf 12013707411) (lf 12013707411)) (node (lf 7047159881) (lf 666610814337318926) (lf 7047159881) (lf 7047159881)) (lf 9150666052579048063176) (lf 3457383)) (node (node (lf 4228128791) (lf 9371972927815693402198) (lf 4228128791) (lf 4228128791)) (node (lf 8781650092016033906830) (lf 990888684977258516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192074449) (lf 139646432804871)) (node (node (lf 90673421238059478307602444) (lf 1022431474555158548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9076770979996205891734) (lf 101165404979226) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496543863466164280) (lf 1135006070465789980))) (node (node (node (lf 9597722763) (lf 1144031961552699436) (lf 9597722763) (lf 9597722763)) (node (lf 12685025441) (lf 81373255860236) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076771388835266596) (lf 120958896029756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227973)) (node (node (lf 98966248267908) (lf 1117004865827668044) (lf 98966248267908) (lf 98966248267908)) (node (lf 13893214411) (lf 84671925010446) (lf 13893214411) (lf 13893214411)) (lf 1958125) (lf 3506547)) (node (node (lf 11208532131) (lf 9372063005305799114848) (lf 11208532131) (lf 11208532131)) (node (lf 132506252353743) (lf 9932619796) (lf 132506252353743) (lf 132506252353743)) (lf 2007267) (lf 1135019264605519879)) (node (node (lf 16174686353) (lf 1022420479841370138) (lf 16174686353) (lf 16174686353)) (node (lf 103972048137830297449857048) (lf 118757591285786) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 208915598835772) (lf 1144027563506122780)))) (node (node (node (node (lf 1335443) (lf 1135030259721961500) (lf 1335443) (lf 1335443)) (node (lf 103916265447573) (lf 15235055652) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034196172) (lf 122060555943968) (lf 15034196172) (lf 15034196172)) (lf 3162371)) (node (node (lf 13892706443) (lf 9150503893848021368884) (lf 13892706443) (lf 13892706443)) (node (lf 125907840311491) (lf 990893082486964236) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 122060556238916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408215)) (node (node (lf 14563877015) (lf 8855464089352839921742) (lf 14563877015) (lf 14563877015)) (node (lf 121510062301325) (lf 107761669537806) (lf 121510062301325) (lf 121510062301325)) (lf 16175177933) (lf 8925839388)) (node (node (lf 2751782949) (lf 1022407284762116108) (lf 2751782949) (lf 2751782949)) (node (lf 117661905731730) (lf 90170020102166) (lf 117661905731730) (lf 117661905731730)) (lf 7852433461) (lf 1117018059967332359))) (node (node (node (lf 1171591) (lf 1144052852273938460) (lf 1171591) (lf 1171591)) (node (lf 1515577) (lf 124809335242812) (lf 1515577) (lf 1515577)) (node (lf 53332287299617) (lf 118758262374436) (lf 53332287299617) (lf 53332287299617)) (lf 3162383)) (node (node (lf 14026940559) (lf 9298122882434240004148) (lf 14026940559) (lf 14026940559)) (node (lf 8486466154191170060422) (lf 990906276626694156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108608659657) (lf 3375457)) (node (node (lf 18143888187405) (lf 1117018059967332436) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912858267791) (lf 6789122476433113088020) (lf 114912858267791) (lf 114912858267791)) (lf 17114718439) (lf 138546786828293)) (node (node (lf 15637749925) (lf 1022425976594284558) (lf 15637749925) (lf 15637749925)) (node (lf 119311441748119) (lf 7231844337501482516506) (lf 119311441748119) (lf 119311441748119)) (lf 7986798679) (lf 136347495268380))) (node (node (node (lf 1384581) (lf 1144027563506122796) (lf 1384581) (lf 1384581)) (node (lf 1548349) (lf 1859804) (lf 1548349) (lf 1548349)) (node (lf 1013431976446263456) (lf 14765391920) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3309873)) (node (node (lf 14161207443) (lf 9372026952319524274228) (lf 14161207443) (lf 14161207443)) (node (lf 15638012103) (lf 5903633721598635327502) (lf 15638012103) (lf 15638012103)) (lf 9150666052579047833768) (lf 3391851)) (node (node (lf 4228079631) (lf 9371981935014948159574) (lf 4228079631) (lf 4228079631)) (node (lf 62128917192783) (lf 7674674278363839266836) (lf 62128917192783) (lf 62128917192783)) (lf 132506789224625) (lf 1026919677798285319)) (node (node (lf 11812520078) (lf 124809469132820) (lf 11812520078) (lf 11812520078)) (node (lf 53332287348821) (lf 882790193923866650) (lf 53332287348821) (lf 53332287348821)) (lf 136905641238745) (lf 963882476215304220))) (node (node (node (lf 13624270987) (lf 1135030259721961516) (lf 13624270987) (lf 13624270987)) (node (lf 12617973920) (lf 693631312589963276) (lf 12617973920) (lf 12617973920)) (node (lf 9003074085041039229124) (lf 107764756545596) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211591)) (node (node (lf 963853893275631750) (lf 8855401037858544992332) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1679437) (lf 7231844330904412749838) (lf 1679437) (lf 1679437)) (lf 1958091) (lf 3424633)) (node (node (lf 55528894275619) (lf 9372063007504822370404) (lf 55528894275619) (lf 55528894275619)) (node (lf 123709085556881) (lf 990900779605344276) (lf 123709085556881) (lf 123709085556881)) (lf 2023635) (lf 117653516222471)) (node (node (lf 1466531) (lf 124809334964250) (lf 1466531) (lf 1466531)) (node (lf 136903762043081) (lf 127553684439066) (lf 136903762043081) (lf 136903762043081)) (lf 139104664395965) (lf 126450682986524))))))
set_option maxRecDepth 524288 in
private def p19954 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5e37686d691b70aec24e489f8aa6079c0f0484b8c42238c3b2842b117a0e5c21688a705e61414292851d113e236c425835d0faa022468846278a0a149428e889f11b6212c178836301120c2c34186270d6604bc20b4d5984d635aa68ec70b0d811ad62328d1c8c4309c46ac86b50c421c5c6674d599aee0594470825904be35646bfc271199d35f62dc85310c1935ee05e80a0847b03ec11e4d79855a12326bbc12d02ca2384693c6c31a4d0596135825904aa15ec1008d7111b605946b984f703ca35d603e81309ae709ac670cce104a935c628e86029adf022414c830c9adb0bcc1cb84129ad718146b4c57b04a9350631780508cdf1af4337476b8ed6105268ac397076d1d963b28d1511b6354c471853d03e607846a088a706ee159c2b281b909f6146c1a682df092e13726abc51f0ac134fe2968d449a2b355c4708d151096145c12f8d3f0c36238c29685bd1ab2183269fc5470a92238c69f88a69acf160412a4d658a5a18326abc7651972106c6ab87d5113e22d435982f10c4e1a0c1358ce9119e144414c830d0112212a370c53d0ac913d637084f49ac714f40f04d6181f62ee26afc5cd0c2935762cb88b49ab718843844d598e261c5c31386210e0e1ad468ccd1909ce17e26abc41b113e22d46aac2f1198535163618d270d661834313856b1a8934ce38a86b29a4f105c20a84ed1a651d963b28d159aaa325a3b2c26b0ec93416033806b02e51d9668a88e1118e1da43b28c971aaa308c693827704ea1c246308c750c421b046824d538a72186a68acd15118d1b0e38987170c4e188438386b51aa5189631286c29aab09542c0827111c618762a3861c9a0b06b42228443016e0b4c08b80511a0a091a6a9c417082a139c2b685f29aa3036c0984d4f81b6040a695c52d1999349e12f8d268817108c65c44078a2e34aa1ecc40700d6102a1e9c3d90afe0f4a6a6c2fd05f600926a5c5b90a62183a6a4c4690a820aec2e784a29a4f349c2fc4d479562051463c4cc588ce15ec6628cf10372120235dc6250d75351638385f29a830bcc6a08d1e9a87145469f4d418a6a34de69b86b49a7f34fc2f987070c4e1acc3898cd89a7f0bcc29a856b0ada183469ec38b082534ee38586b487170e2c35a4d39804204c269bc38b199905962968ccd0e2e188435a816505e6347a69ac12d082d34ce2b7860c9a1b11ac23680248d0f16ec30646238e1e1246376868684f7106c292860682cb229c24888d708d214b468681951a6a059413d825503f216042de82710c1e1c4c38c86270c461b943348553047a1294699427b9a1a11a469a852d04f5059668684691a6a14b40f3816504f7097c13588e10bf21c1c2de8d2482cb09c412a85bd04b204b40fc8d0d032a183c38c871d0c461894334864d046e08fc13d816703c602640b24d339a66127269ac5050a16140c17b889e9a670aec07d88bc9a631c2438586e69a5f32fc3724d2d8b2a17ca3b5c12f0fa912462dc84890a5a06543b58d2d03f216042c38cc5040201a403680fd04e2124431187190c1d124623286690daa08f424880fb055622f41ed83d708521042696c2551096143412f85b90a5a09ac4708d2b8bf234a63838d258c4e1c4c3064d23982e345e5bb813f1565343668b854711c616f469188e1036606e42948195032e14f446b88db1a1a183431087190e12188c36a8d249a4f145c4254d099a121c4a692c5090a5213f427b8465091e129c46784810b1617ca691cd230a8e16f44714d239a46151c4714d2384e2345c0d981b91a26233c2318529032a184c38c86230daa065c29e88d711b6348c2474d218e021b5268bcd17033215242a388a711c60bcc6904d23894a129c68988ce9a43235c68686210d6a347e66188b48dbf1b7c27a4d1d855a124268dc6d70dda1a8a68cc4130ada17da689c4fd09ee344a68bc76b1a0d34560b587d49a1b16e42948d0c9a27169c2404d1188260c2c687c6b30e2a1a0a686c7170c19342e3598d098e2a1c1a683c54303353416336862f8dc618ba681c28b057908ae01981b302ee063a112c2250af608aa680c7050c9d036606c80d70b1133fe0fe825499fb00c42d280f699f70eec1e1858899eb125c16f8cf4868b05dc0c64291868a0a4267cc2f70a0533d60218cf481df03540774cf781aa048c0774cf58336008c15f4cf3808a0b7c0374c25984a153c60d4091805e0242329c7050ca5000e021800299e306cc02181770335000e0cd801300dd000600480030002014415786290cfb1c0c33e4cef8b8a33aa676c6270bf71c1c2fd4ceb8a8e185a32cc18104c21962674c5210b4e180a673c24d049e01ba666c5bd04e2184a342c0d301e9196614c859b0112118c23b86cb0c4619643428ccd09e60c32672c0630811338e38a86be8717188438b4387870e019c1c54ce18af6180a666c5191999332e231859d0a26332a66fc39101d20eaa66ec525083d08a60fe822899b7119c23f4cd98a6a0bcc306856f0825331e0978cc699af09840c080e91691335617185e499a703ec0b14cd18b32145c13185f4999f16f43084ccd81120752665c18108ed332635986b50c4e188438387170be6138c3064cc785e2105a36fc70b0dbd33160ff819a99870e442094cc185160b642d182a4997f1c5438942c18c4a1c72148c2910581136617782ad0669135e26b806d09b1) (ReplayFast.packedGroup 6 0xde422f4d6b82e2339a36cc1c509b51b4e2c784a90bad1a9669d8dc686730bcc1cb86d30db234ec6b586a508320ce40ad83b89c6334ec2094e2f8d421ada716c12301e538ae71384168cbf18c432f81ec8e2b144438a4dd99bb23552714c7171a76355237fc6ff1979389e68585f49c4b145c2fa462782d604bc313476b9a76356c3b54e238b4e336a662c5c900d210042f68cc50bd1388603e80a09c3f0dbc17b834c9c3b171430a4e1b83e207bc0374627882a189c2214e1988e6385e1d3869b0d9d180620f86009c2b14542f944d98b9a33aa1adc35b09b1384e1358ce89c23163428a8e011c1f342c2f94e0d8d1a1ae2705c5250c0538262a28d5e9c0f0f8c65a4e05819205ca701c625088138061cb8dff85e2104a6fecbfd029e2ee26fdcb0902ae2ba26fcc167050537de2d085e69beb070c26d4df385e6104a6ecc3a71b331a5c35b4d7981b603f268dc3d307a20e7407e4cc58b46136a38ac29908e51c2e0dd818a8e0b070c26f470382aa308a380c5c50a8a1852345c68b0d420ed21a7c4ff069d1bfe63a85d319691be614582be8def0bc427a400d801a18a237ac4651a351bb61c18d988dd716fc6bc44d98a66136219dc3130675184e23286128dc717246ec46d180863312239c46308e503ae01480ea891b119424641878056061a0c2c02b0309060e0158182853700b414d429d805a0a72045c02701150236013808c811f009c047409b806e026a0c4c02b031103b601480ec856300f415842af807a0aba247c465091d1b2638586c88c671c5431946c58e2a1b4234ec7150d39192e38a864a8cf31b8c33c46558dc6195231cc6e30c711976371865c8cef1be433b46a58d8a1a9234dc6c50d351a2636286888c9b1b1432646498d8a192227ac6ed09e91b7637686ea8d971c0437f46638e02198a34bc7010d2d19ee38086ca8ce319c433d46db8ce21b72358c6710d611a5633886948d0319c434046bd8d7a1b6a32fc6bd0cbd195e35e86568ceb1c1433a400d8e0600322b9c6f70ae51bbe37a85728c671bbc2b940518c660142318c63100a118ae31580508c5318a4028447588c611d223bc46308ed196628c865880ff00fc03f4d01808234026bdc03f1af536ae2348daa9baf0dc46eb4dd18a3e374230dc5470c35341e0218d069be3030c0484d03808a340a6a7c0411a9d0a460228290868b06cc1a24cf7806233da67ac1b919e903be01880ee9bdf01e4048419b8086066a15fc045057d0af602282bc831b00cc0c64095805e0252149c46b052503d601880f481e300c407844a388d2128a342c0310d0903fe02080fe82070104081410180820402050c03f0141024e0178092812f00bc04b40f3806203ca07ec04101f903de01880f68903119c240448588ce1212250c4690941127e234849e893b11a424e418b8066062a0c9c0330325063e019818e832300cc0c842a3806a0a8a150c03505410a9e01a82a6854b00d415242a9806a0aa2241c4670905121e23384869bcf00fc6f3447f8a3611fa660c0351981187e2c685f2801b187c00647098e161c242fa4ded8baa1bf46f5c70b0e1217ca6f4c39b073a0092347cc0f190610fc64243f7822200b41fb433b867611241c446138a62123a160c535066e184c160868e9bcf02fc19e807e9bcb15dc2be85e480ff01fc0504de38b46132c2f248db8b9214ec23484c111b5378602283d2996f32dc6208471193d17be2e483d50af217a22f6c5ed0aea17ba6efcd9f08c137765578b73027e304a6cfc4031b3d376e099813f1505376620083d69baf14ec17b83529bab10041e94dd3970e04fc5634ab585322ad25cccbc31732056c5824beb802a005c0984ab596f22fac09c8ab49ba314ec1b8856486f714ec1bd8564880f16e429884069b9f32fc3634ced99da1b426a5c1811869347668e87088e271c543898d4a8bf7165428785fa9b9b165428785f49b9717146d6465b8dda196a6e4cc2f16da08446324dc785e6330a6e2c13913e5370e01880330b4a08a26e0cb47151604e45e34dbf8a760ddc2b24dbd8a6e158a6ddc39708291a36376868c87ef0e941fb4db9877a16226dbc2150d9b1b3437686649b6b10a422f4db3833e28926d8c53b06ee15826d7c0e90e8136b629c86169b5714dc24f4da98b920fec2f24da78a7a07cc2b1447f88ce11fa36ac6d50e021a2a23fc5a3099611fa6d2c6ed0d9918b637c862d00a11a4e34980509b4717d46d0c6cb0e021c326c7cd911b1e17a26cfc40500dd363e0938d8e8de31c2c378857287ef0fdc0768d9d8d521906382864087ef0b3c1fb46ab8d561be46cdc65102d9340608f80fc8c6b340431a4d99880a365e1c2806e8cd31c043344d958b3a1bce38086f30ae518fe381863e9a3716fc1da8d1b09191a463488d938e0a18d26c8c1291b1f031c0374d8d85ce17926c5c0c900dd362622984209b0f0fdc317c0510c5e1ab2349c6930c591e9635586938df21a4a3d1c7a30f4a01ba6c2c0bf00dd360e095806e9a3f07cc1414ce383ee07d4037484b8a7a078a3b5ccc30b2e139c2f947658b9614fc30b46b3888a189e67186b2847b170c11e46218c42238442588c70c4e1f52310cd8304be188447187650a0a17e438387150d66347c17988a7085e22f41cb876a9b0718844718d8189ee35de6b386168d431c043504d6b8d8a1a3a688c4711889)) (q (ReplayFast.packedGroup 6 0x34409c80ec9d6b01e4049409b80e6026a759c07701720282758c6cb0bad22d62cd859d0b1e22d21dac5b507c60ed2755cda108e5300e05480a718052be605a80ab15f12d2e014802d00562d2a748c2d314a91a6e2cc869a8df30b6437c4e838d961c6273ec1750305399e09280f69cc304a4204806702e50536044814c95fb030404b4973823604024acc079026124ae05c8096923f056c57e48eb8cc6085a46ac26d1d052296074821690bb07ec74247f184ba1b0e10081028c9b33ac323c58104b9189613385971c49162e2888e908a530bc418644eb81d20eb211ccd4104710e7e6998646847b038c1cf801d026108e635683f28453036c07f416383f608e2072c23d0a52058c20d80e512b2162c214892a81cb09ac67486b70d761c740728229125609ac66684eb04aa16f40fc81fd0de61894745859d1279189675588b2845309ac67480e50d761c74214826b19d23a5c42e8915123e1fc44758e5f0cb22292072c6b70d2e1ae46d2894d12f6242c41c83910b36144414c83ad08ee0394074817d11be16a41144163886a10dc4b981628b171054209812f05e21f9a0b1c26b0d8609c42de8ce9083e149475186031cc215d42bc858b0b423a7c6bf87190e3a1b2c32686251cfa0f741f48801127a22cc097816b048a058c36980f91cce2352361c94d07221b0a757c5410b9e0aec24e4e9b81d220e24b9c26b19d21aec38e86b91b4a10d474d85050a4a17f46bf89729d5b06042ce84749d57166c466497392e62534485897b0722166c6ec829907ba0fa4239898f094a17242f24e9b99d21aec38e86b71d46180c2c585a11d3635fc4a6897b11be0e442318ea983f61bca744c12f082925667448959025e0e444004ea78b2e17da6c0c5a3090d08f611e8d6984d635a46c086029d4b031c0b94ea38b5209bc3014ea18302085274fc8351293252474ec12f1d330e4420a4e91853211da744c415082e0e44179891484a7094c2c445298a5208f430d899112963a2c72f88dc9d030e2c20b45298a5209c42de8e531cff3a7c73f4e61918a3a2c49a4e5d872239624a2c3fb124514a629489451d3625341c88839025e105435b86bb0e223a724c2c2f71307150473049458a52397c4a6839111be166441c812f01d2105435b86bb0d2e261438883ab0b8e3a441ee8e5c917713c420946c3882a04bc41c4529847a186a271c5170be508f645d84e3128a26444b082710b7a03ec1cb86c30d6e1aec33486a10e3a0ee466682ab0a5214c44c18e5f11ba07ec744823d0b2606544c685c709451b0e3618dba928b22ec271842108963a0474c44a18b46128246ac8d51d162512740c2710b7a3a0440783971d421f4c7218e5910693a8674588009d33258c1cb85c3107204bc20a86b70d761c4474880fb0b860e5c09784150d6e1a8468a8e43131e0f844a64e4384d2092413f49238b923a3a490c5991c85138e21084291176138c4c889211d2e0bcc38b8d3b082e1b0e097883689c7108421488bb088e3a642b6839109c63a843f88923025e1b0a750c421088e22ec2148e9907220bcc7508421088e22ec2148e9907221aec38e8e971299138e2e48e8f09c61aec48a82f31d43105c74fc12f1001138e388871d129a333474b84e30fe2390c4524e9992b21adc35d87110e3a3a6474d89231d2e3a7672f8e9092473a6c49182710c213a6e2de85b7131d3a662e48e8f1cba3a446668e9709d622940fd85990de53a4641c88df03f616641328e910de5261646f898503f616647424e978a6a333272ec56b0b7a170441c88df130a09942fa850f12f6168c72e48bb884210ac21688bb12c2248407d85c3072e0bcc20986b70d420ee4156876513053a5607d83e11a2922ee49588bb12b13a4e28a8e269d2313942fa4e8f8b4a09242f448bb8eca397c45d495988261054179812f0fe122ee4ac86b70d761a8438888bb03f616643798e8509ca390c41648bb92b2229445d88d501f60ab41dc49598b82170c4ac4e8d8b3233246934e8b872216f40fd859f1c773a2420984ed09e238ec6664e898b7a1adc35d86f30e3a13ac6664e878b7a394a742c4650b821bca741c1fd04ad3a060978e7f8d86184273ec5b70bb2110c122816b0fa539ee13285990bed39e606e825692570e5c1c8892a9cef03ec2e18d149ceb047c0804e7380ca01a40b94e718a8e35da737cd0b082d329e1d98ca69cdb018c1c74e6b823603f2734c52305491a4e2a4850286d70b540d8869306d539662d88e589ccf0aec1eb4deb9bd61c5a696c50f1a59394e1c88e529ccb049c0374e518b8e3942731c7110c920522730c2bb0699397e1348cfe9cbb12f42f2428f8b120a3c15046158b9614fc30a4e5b872e16ec72cc58d1a53332420984e709da34a42f94e578b3e1bca729c5970ed6332420987171ca5395665f84131ca713b43064e51897a392a727c6bb0829393668485f49c97150c24e4e4982f2062a34dc0e904ca0eb42fa869b0e21380e29385028943171c25e85e50bce0f7412683b50556127425084f71a0e05dc24046999c061c421dbc14f076d0e9e14c83a7060e124434c4e47829e2eb2722c3a51719390e13285f49c2b165c70a4e41853619c40284e3f85ba0b7c2f24e3d8baa1b1636286fa9c771bc438b45738d7615ca711c5211c45376614c8dd89c73356c37e4e3781b638d608e80fc9c67) (q (ReplayFast.packedGroup 6 0x37ba31ac63502d93dbe062831f1d693db6064838e9ed702fc1c44f698a760bdc7b3c51f0a053b4628a8ed09b17046c6c54f658b9a36b27b1c2ef060d3d862bc857f0bd139a616d82bc8937148424d4d778a8e078c13b8d76865b39a41964f5f81763882425c1f310953d760608dee9ddb16347764f5b81220c920bcc10702f13d666a086ad07e90a361508f3b051a0d32039c073014a02327abc03d1b3536761a48eb281db03b46ce83f29eab1a040284a11818a28427a9c343017e02827a8c637011a0bfc1504f4f8422091a7a6c4551e9704a42084493892614f426f4f498032024275dc12b1d753d1e24b819a9e8b04e479b4f4385ca0a927a0c32301253cfe09585e305d6103279ec0c101213cee14582d905413ce6058830501193cde03a808c9e6b0b1c1574cfb8996146c2b14ce581aa3392322c03d0c8916962d281fd19f53cce007801500dd33f667e80f09e63018c033841085470a341514cfd99fa0362797c541093d08a610f8cf680f701ec28141b3878a08a20bbc1b302ed27de01489f68453047c1144f2d805e03040374e09858a0a24157829b0cea19fa217c42f1c1113a628d8db083b7076c28141d781a2084407541d383a613a40eb4f2b889605ca07fc11f078a03fa794c06b01e5063e0338065054a008c0c74f2781da36741f84f25868e01fa672c12501e106160338ce482eb067c0ba81849e4707140de84809e430d247104f1f8ae6106278ec02d059e35024d2c9a5028604dc4cd4d0d80fa343278dc9fd087e27ea6d9c43f1469286e05389c0811f0c14058808e834b06946d98a1a9e33045408689d893ef350432180ec934b27dc09a89a49e2f02b403a808a82330b8c15240d38232034c0784f15817e01dc508c31f012506960d581a514213c4e05680b513553afe316862b0c6e190475f4f1186460a9a4e9ca59134a04fc4e94a5982822962317c01500a6024a110c2210c5d3c2e52a843f14b529660a1899687830b741e04a5394a610fc52c4ec193b210fc4eb4e3f826603441fb482794c6119c23488269c33048407b482d81aa03d2413c827105a12b425888228c5f119c236862e93d700f401c89ea905b119c234882d095220926c6c46908da066a678cd990755330628882991c312cbe52283a514b92c9e1a18eb29647119c23582a4963f1af431843c188d211ac1e082be9617297452b843f141d2b6e18c882f85c20a8a413c46708d2209c41a84a7105d1e5609180f68f1726bc09f89dc8f07066c0f04769818a3b023afc57d0aee0ba46c646798afa15dc71f462f837a063a304c46708d201ac03484da8b570bcc20b449b8b4e182224cc52d0b62183a010c03900422ba223ec62f07e10f2627b81e284570a2c1524021807a2c8c6788020844719e43564021804201ac080402184562c9c01e8b2300762c3467a8b2f02060f2401e8b230042007c06982bf15b6126423e85ab054a2c7c1d2878b0f06174c2388b1304462c2a23ec3c900762c3467c8b130ba61e2c3b483a504222c7c585847d0549126601e8b2300762c3424c85750b4a33042d18f0b163e2c2c1d284710f0508ae01e8b2300762c3467a8b2f0792047c16e80ff081a034c2d28cc10bc2168c56d8b1f162608ac585821108e21d7a1e4c03b161a00f459189c70f2a047c1e482dd01fe008406e849b057d1e563ca803d164633c61e68b2c8f2b00ec586803d16461e5424d89c70f3f03740814795964e00ec586803d16461be458f8f1119e233d45858485165e11c43c1879507c21e7a788ccf51e2204742f64f1181fe33d400f8f0f8bda3c360db819a82ef05dc0c543b5872e0ed2785c18f045606fc24f4f0983fe0952783c487037e336a782c12501dd11ce2c784729e07171430b4f018192032c1404eff8ace09e42f64efd99ce01bc26a85ec9df716f4307498385ee0dc44c14d259a4a1bea77cc18118893bde0de81929deb14742d08ed89de714dc26085609de314747514eef8df61762694c5bb072e34a2749ce931c013bb6726860c8ad3338c2b3c56909ee159a375c4650dd53bae2d08d7095f7058457d4ee98be6342c6f94ee783f6170c3194ee5823a04021e8c2bb0b9e0f426cdc62d1b353b8e25885d49c8b01e412c4ca39946391465a4ee18e321b2c2ea43a38cc61b2c379821707461762374c5d70d961ba276fc5cf09393b7628e8ed89db70ff422f4d5f8a72357a76cc26b0c051c0621687008d9f369435c46898d121b3a66ac2a905ca335276bc1bf03253b5617282a89da707ec3194ed185e20c1a767c52d0a160d8c2a84ecd8a4a3a8a765c4a503ce154a113c581044d1b2636486e69d633ac438c4ec9896211d476385d688e712c42394ec78d921bf2762c5090be534be697860c86af14242cc85f2865f165c2f940df870e0e3c05f835681bb037c06e8588865301dc05c8090864b0cbc27d8328862f0c9418b850299f304740db82508d570a94150852319f1155e2ad85570a05013e09f80ec8097013c02580470d560fc20c1c2e50a3e060a761c51b09b90d562298564869f0d3c1aa463d853619c431e440f80d2103a760c31f071d34062a78cbc8caf036c6804645859618b231dc0fb12e62eca0c1c479054505e606780ec809b05e40c74049809a012402781830cae191431d8ebf81d600140454ebd81aa03c275dc5e304a13ae61fd80fe9d6f) (ReplayFast.packedGroup 6 0x1592290c5211f91388e14a84a51c45357e2158d5e9f6b14bc1af8fb49f2f173c7cb4f9b8a760d421b0c36106693dfe2c98f7e9dc7163c7714e299c52183a6f9cdf31e0d3e662528db093b70df44ed4f9785760f6a7cac53b200d3c1e29a860e9dbf3a8c142449f8b9e150c24f4ea380ca018c12849db8a3e0e820b1c24502c525e61c885b707c234522d4c26f0b523a8c66e860492d704bc5fd48c58b223c1a440cd3b1d3921ee2a18ede8e0b14dc7fb42158cc608522f9c12f1fc21832249c625056b04bc7f640578b2216dc02b8d69056a097c13484931192207c12281fb01d2085c3308421072225e2249c591056a09a402b85f30e0e34cc67585811fa10ad602b8d690b6e164472f8ff90842124c2f9870707220ad4096825703f222ea249c87f1192207c074826116d10ad66998e9880af015c4ed88cb03f6091415a826b0b2222044108ff901d2098410b89d10cc20e4476944199a760e4420c84f11f2d015e15a89db0ba228dc43d826b1e12126c12c82550402107c29085a71f2a3e6423383150a06150c38284931f36015a43dc26b1e12064451b825904aa20b40fc887b0a5a16dc2c883911fc521ee462887b1036335c4b54a3784d6147467049dba0060ad24bcced3146e1e544ed42b5856a397c4bc4f07848a07ec13288a4856b108472f8c95056a3f545c5822f01a62eda15ace5d119203a440f429f81d22e1a149c2b50525015e2918fc91e0e0a7c02b80249eab049c0b949798b2225e441088cb048a07ec73d80e904ca23ae475870c9e6b3d5479a4e2f81d218cc7174d21895a16dc69086cb091e08b42eb50098a36369a803c3711aad40167698eee9c9b098c7264ff78a363fda45dc70d0e0e1bcc69988baa00709b467f4e2f8cc2085a68ac0fb025e34547178414a00309146344fff895a12327fec5b11ac91a1e6dd838b0d0d3fee0f98dd09fc7183438c8fe30e2d375e1b88dd69ff31e5470c827e8d9b060475686cd04311b860c0826116910e860f986e0840b12c428385b10b221c6c38c83a11b4a1b2c23a82050bad36661d58d9908250e8625884630b62164438d87191b4a1b2c1d086f28c0f14743034ff78976158a7fac6170c32151421945f38be617dc28b884504ca1ee27f9c5350c193fc62548eac9fdf34cc6e34fed9a163a62783c18b1f323c1a7f5c0bb01413fa66428c8d0ba631927f3cb8b19660e946504fe58d963eca7f1c6f31a7622ea6f9c38b1be53f861c58e989fbf03a45c54fdd8a7a140a7edcc8518fe0e945b64fd985be0f4a7ebc5470a053f56639879517153f4e6108b8b027e2b227e8cfd104b9383e7078dc69fa304b474c4fcf86e23f3617b832a85530b841544ed38b6e3b4a24ec53f09393f2e17182a89f9300d401984869f8f12947574dd98722376275cc4051d713f162d18f949ec70a647b14fc381d21dba7e0c5c709390e862ea83a108e53efe021804509453ef6178830a8d231a441b4448f8a5612b42d9848e9f7738840f14fb3895a16cc2eb468988ca3eca294c6890a513ee634b83ac9f6f34cc7d3429f80460a7c7ca4fb18b223ec2034c06b00d213821cfcfa7073e052a7dac507096215427d9c5bf0de53ec623285b31f2d0e8e2c883a29f5f0ab419c86ea86030c042aa46c985321b22754c5b71d512f265aa8bc902722a62605cb69154a04fc6054fad87c225a27d5c14518153c7e1c882f11e3d3ea60918ebc979f0e44179841895372d5c5e78139153534e62cd82991a723e9e1c88fa49d93141c7644fa585e21062364c507096211cc36485529ca318cc3634d398d9e11da240c0c3012d0b662e3849e8543007469c407b80f637c2145c5a3097a3944240848505b20a2c29182a097ab2d845ea8139153d3e8e09280f28573011415c80249f4303146f74f9f83c2077c2a48e20946f28dc319490d907a19644864e9b872210626bdce9b11bd344e0f08d7b03c91c162d385211f321c143858d129f3b07fc00d825c9f3701f40ef4f0789be120266dcf0709be336a249c1770926344a7cccf9500da0b940c584808d8b16cc29584ad091e1b142eb4f9787221bc27cac4871e0e062a6ebc51f0a760bdc6eb834d065208ac1954d3d8d0e0e5c69e4f9380f202527c8cc3503a22aca113c575044d3b2e2a181e11d96127a433c80311ee02244334f8f8a1e165423a4d27825e349a7c6c4b11d6212624a7c58f0b2a253a7c5c51d10c93e262fa801f9a1235fa00dc01b003e04c2715c2f11c551ba637485529f0f144c2ce84b11efe3b1c7564a8d811209845464e459c8a02527c2c2f1112d3e0e74184989c9b39343074d978706365a7bfc2450b6e175a7a3c5091efd03b608880ec84470b241114eed8b623bb274ac5c31d2937662cd8dd8998b01ac6624d8b8082362a0ebc10f03ad124e0dc8492809f043402746d38b661b4a75dc1c51d7539f60dc8f46833f067c73e44738a0e11ca78bc1351e2d1bae29986ea8137029404d4c038376063257cc0ab1805184e05b8af88b7316e43094021806e0082115c2d904553e061718b229a070b64681434580660d127bfcdeb1df53c9e0888f269dbb3dfc49888610a2e143449c89350b4e3b727bfc51310c13df61c5860e9ef70bac2084d838382360a111c10b05120ecc14e822307e53de606280969eef00e4085862c9eeb168c2404f73817e0d0c7104f718186)))) (q (q (ReplayFast.packedGroup 6 0x256a0bcc4fd0a0205e41f989ed07620104686835108653c6e8228a449b6740fc09f8a4514be2b6c0568f1b1b6641145234db380ea009c233846b0c8a18dc827808c942f40fc056802720a6291452f8adb08ce11ac59182a7045601ac17f8ebd1e3601d409a808d0c6e285c3228a49087e291a50bca17036236ca4e1c08d00e601d44e1902f13f908864cf82211345285e0d881ab1466088450b49dd93fe04cc4ee4a3f93fe04dc51f46cd8b3a1b32510c03d00762882829c115022628d250dc0b51435414602b88aca09f0bfc153504d88962982825c561104d412631c808a94a3119c23582a714a20bfc1918073135537d623384690abe37d2823c46708d63c42812ca63204a295a822c467045540fe81f8a60a01b010406d900ca0870324820c12902e540fe5228a0f1646019c0358f2b14bd40f60608172a077034c1eb40f181aa2c8c03580f0a07315f42c18041008a0f5a81bc275205140d6062831f012d40be01f902ea06702ec0b9503187e22ca41fa500d88da11ac017900ca03f0cc41574df180ee37c280ec57d0aee40742f349bd8952129c2fc49b9937a053c0a889b89a63154c698881c93d315f423384690aee407c2f349bd93d2056c4de502f806211b4235807d01aa0092811c1b903353a462c282549447288c52342d79d220b5c16a8a4e9d233a4452d4adb88ce11ac56d4a2394aa122c5114a27944e298a799c46908da3c32513ca270916293210fc21f0f2938fe5318a4508e2287a597c59b165d368e4f28e3f140525ee4bd902311bd363e0e2857d08ce11a42bb86d91b1e368a048cf33012140ae175902a9b8b3714816c13f026a2722809c1c5202540ae0e1896e9b4713f427c8564965f143c6d149e7965e27924ddc9e7137605544f94dc59b8a272a509c1a9035a284a814c57d0aee17a250cc2111431409e50f8a2b039a26d226dc46708d2019c03284daa04b153c5154c0388ce11b4601502383022242810c005009d407e2f482eb1be9343606d8d0ca03b15f423384690aee135c0dc85e920370bac26d501985ce0e3272bce57085d3f0e7e187449af735ec4a6501385d225ba807c83d11c603a44a84fbd907a20ac25488329ddf239441f80e912a53a7e21586189cc720cc41e84ad1071395e02b893a9b0b0b9c6c24e4d988a31840e68aca9c7b015c2174ccf984232cc21f8cac96a703a40c08b5291d716c42c88b291caa3bba269c8eb0be90e5626984d500dd0e4e610813f026a2e2c75e8bfa82ff1634807414b8a6a3fc20a3c42d0c35021e2608fc0810b099440e400d81d2405438886490296021404381470e1a1a5c3878da50b2e145414c8da30b161a6c1d781ab05ae05fc1c98395022a003263bc29916f1263e27981d4931b0ecc5dc494983fa38f2447c0e9171920d663b8aaf028a2dca2fcc9491ad2263474f86bb0e2220d444785f8929339344c78835199e1c5c69d8948911f099c4474e4d84e2263a717c71d199d33b61c8859f1c5d2c6e28b8e4c8d6b145c13385f48bf31ad42fc4977827e2a8a4bac151163525c64b982828d6b145c44744e78b7e1ad2187c3911cad0c2618784e7061125be234846709b9231e28a8fbc903b14242fa442f903a10bc12c487d83fe0972217c269118e09ac4ba887d19a21c1c65f881d085e1934667897692ab398c66849379756055458b481d926e25dc43e8d6912ea20744aa8269118e33443838d33202525566b4897510fa2074133842f084231da49bc42f199e1c5c69d812d1d3224da48ecd33197e105c20a84ed0ade183a45dc01b03211ad629986b4885f10bc72f88c6885f40644b7891d203625d421789550b8607ec2cc887d072e22ec668496f866225bc6d68d530b9a10ca4b7c3310a8e25bc0f28d1300fa19324b7c195203625d44b8852f0b3221f4131851719d616bc2e685cb12aa25bc67686b4a03735a480cc27112ed405e2cf80e90431405628a8920a02704bc20b841505e60e5c48e842f12a9403603c8024876b2ca44bb83df12cd0aae15583b49aaf14e46ab4f83884232e2771c5b11f063b8a294c511011214a2741c4b11d6139566998e548717371c1c58ff296530fa402b45318b623ff47418ee2896f324c0ac8b28875b16ec408430d9c4e371a088c2f10722144414c8463201a35546ec86b90d6e369424884f50d2e1c5418683070a620eb40d582d50162044425b50118e0e32fc6954faf8b7e3eba6d1cda30e2934760969010865f142419745f79a3a17da808cfa71a16385271ec26904ad34266848ea68b7316cc71e85b8a01f16cc28484ad1bd93df67be8dba9d6316c47588ffc92fb12b4253897c963f132c2b344b7963e12da102c2051ff940366aa86cf0b15402e0ac8b2a85bb0b7415f500781f62eda7fbc1cf159134f61788d3c9fe316c43064fb99f721ada678cdc701d20e446784fed83f6167c7f146f183f6167c3784fe1820203f42e480dc9fab04840774fd184020972294c715053214a2718c2f11c6103ce00c806301e536de1308db69f9f1c342fa421599a2098c0c082150e193e3e7c78da11a593f2628f8fc89f57144c7f84ec7827e3eaa2c5c59b0b153ab628f8fce8e2b166c38a494f8b36253a6e9c5131d5936de2898ead030236da369c51309523ab476386d28de7374c60f44e5872222ec2fa84e509ce1bcc35b8cc2893b172c24e4fc986fa) (ReplayFast.packedGroup 6 0x174018803300c210445948b4d1856083c61446db83021d6c009805d005e01842088b290a621d8c0f98ac5039a3172364c7731d9a1d9c0c0826b1d9a1d9c36482610e751b263c4803100661e445a441cf8e8a1e6c39881cf0ea2397c3b386590e75073e3cd829900ba00c4019803500be073c72f826b04a21d1c1228b5d184e084c63141cf9cbe1e6c14c82d500260174017803500be0184128874f04d609542bd8d7109c21d8c36d852d0d922adc0e78c7c8e9f00cc01a82450f451cc63a2879b05aa017402f879d1cbe09443ae874f048a1cc4018802f011203a453647a38302309a3cdc7891cbe1d6c3cbc2d50f0209ac3a582551f0e15ec6b887868f2303a439d4779811203a4539476f8532060461b4755874a327a3a2c78d1cbe148402f805d04a21db40188daf16c91cf60f18d0703bd1b6e3ae84b10ec51a563d084b10f4d1a462968d3c8ca306047c746459afa004a26ec2bb09b918b62b78d64842b07ec12282148bd7118c6ca454d83022a32269c5151c5512d65de891f172d004e25a8cef0e8a1d5472f8791096a1dbc074805d00b600c40178013006600d402f806116a629dc3d180891f8a148c3bc423384663ec225ac4b50c9a017c2a3801309a607943b2819a8a431db412287a889a700446ba44b58f561e4472f876f048a07ec02f805d04a2164401887451f862d8c26984b5006200bc536805d00b62d647958520896b097c13584b50f5914860a18b3e89a700c47e18b60896b1d5428b84d286db166c66042d78a22060469c42d58b4e1482157c07306661a42115c54f05aa197a110ce5f1ccd069671e87fa831b09142ec4179824205ca027c0ad014e05e47898995009e26640c6814f133506367b989b0809f02b40bc804f1e2603c44d980a7132a07644d0818d1352122c110803f1a1a0692110c00108ce11a4019879b08e2267a0d2c0ad02f2266c0bc80ad02a6269a0bcc0a702f2271a0c6c33f08d211ac73441799be2013a078c2e91be9016614482ae809f02cc5154001948a3e0400040099b261904810808c80032914233846b1e8600040ce817908ce11b40c68f33034900060bc903f000200240918ebd13fa053c06989ee8013000478d8a49001240fc5228a5f15b6293c05a8a5b08ce11ac78c89d90052191432882a7064601644d64009948a297c56d903f02ce2c2a000ca4514be2b6c81f822b207e00040bc8a4514be2b6c16b8f1b096a03c408a846708d60884014862b00a2364c3208681054e291452f8adb1e3640fc21f8a4714a610f408a80350afa160c17f8323135604fc6d9808d00e6001400489c1009e00fc68683df07ae407c2194221a07e000421f8179148a297c56d82d71e3612d408a823f08ce11ac7608f1102460a9c4ad822113560bfc3158d930a990006522846708d6413c5228a5f15b640fc1158a5f148a2b6c16b817901e23c6c00084b5207e045411f85eb0c5a08844da862b00a2364c34a854d06da27547d489f886db2b6c1b681231d7a280a1b6c33113ae27241b683330a9e26dc4e686b1817a3882316d047148917ae52f8a4515b60b5c0bc8f1b096a40fc08a846708d600a4316865100b23c444da4059a07e04fc0b64001896a40fc08a823f148a2b6c01a846708d62c8c153805900d60c8c78982210c5601446c9869506d2291c4d5854d12b627ec09f808d00e600044e083b31a1a27b22a6c1351e6d0886014802b004e08844cb44b59e662882115c0a314363c4c03b8f4081e32914233822b207e291452f8adb14aa02d4785811505ae119c2358a4b007a12d44d9802701e218ac0288d930d2a2c8c153806705fe0234039836900e2271419880a0896b29148238a5e82f3291452f846708d615340bc84b51e2226ca25aca4514be15340bc857d0aee17ac81f905315b60b5c233846b054e08ac17f8323135226b44d589a3007a174c21f80b5085e106c35880d3132e00a439e8a5909691ac64d4803d135a15f42c183d713320ecc3cb8f588a9b119c236819d0a9a06c40d5818d142915360ce846908da28ec0d1819b144905e60bc903f20a6291452f8adb05ae1534078903f015a009c522846704563d5c52540f1a07e291409f813513c203c4500454da07e29142a686b1027e04d44e780f113e91ac65228a5f15b615340bc903f015a009c82982d7208a3d5c518454d82f240fc05680270afa15dc2f59053148a297c56d82d708ce11ac358854d13b22c8c153822b00d60bfc5248ebd0c8a27f431b81351385153681f80ad004e291423385d30e7a04d40a1822b085e2b6c233846b16460a9c03582ff0836256c25a803d13d6034c4ea44b588ce11a40288d870d2a1b6c1b683690a9a25f425a8987129e383a4bec97d061b165c186495b93ae3af44fd473d8ba61cf481f46b182f240fc05680270afa15dc2f59053148a297c56d82d7027e411435885d30e7b1cf46cd46b18d6229220bcd03f20a6291452f8adb05ae119c7858a171d8205e451a86b104562922358c1b1207e04fc0568027148a00f43228637004e18ac320846708da11ac59182a700da0bfc046800501d6063450c4179a07e291452f8adb1e16285c760813f14a610f405680270afa15dc2f5905305ae00d42c18469087e28cc2e981b11b663c6c523803d0c8a18ac02886370c821ac40bc83df14a22c8c4e0805900da34346c683d71446)) (q (ReplayFast.packedGroup 6 0x9ac4a882450b6e09542bd8d710db51e7e14c8e170b151b561018d6904d61a2c7fc86d5121220ac13080e901120e7a36ac1810daa335c3f6479d9ad2224c6b4888b0b6e07ec6b4846310d60c3c35b879b9d3a1f0a36dc6db12991e5e689807d03c9082e0358e6c840f1e5c103820b16d51e5e5a8820918591e4645a88cf0b3e24fa3c6c027015e3502290c0bb1e410c0628586dd060213d21b5c0b50bb21754290836a8c7b3ce4182863c8b8f393c717422b835e08aa276c5bd1c5e1aec1c8841309da13c430786f10e2d12f62e384bd0b46179a3c4c2db067e3daa2d3ccdd0c05158655881d1186510c6174838e876b169c4af826b1b4a255c3c489630a3a3bc46b88eeb0a6e23042ba81811ba6332c49784a5053215846d5890506fa0d147ca83d9076a10c461e47898f12169c4af826b1b4a129425889670b42171c3018df70a4a092448288c10302162c49747899b4a1e222d3c26b1b4a169c4b18e1312ae129c3c4cdd31cbe23022d3cef11ae23bac46085a712ce3eac4ab47878b920fec6f1476784021d6a2b9cfef0cc1036606c8fa2899f168c1fd85c90bca17a426784d1049e1d9c02285730eb11d9e2e483fb1a3515ce3b38e3289d3132c27444cd872215cc6e342d58a3610a41bb8db11b7e133416a8edb0eb91a2e135827a88ef143c6e68da108ed188e31188c688ef00ac016859508ed0cd62df82ad0a660bcc1cb868b0669000e0018d848f03000c6c7439580060e522b4c0030ad10ae600182b88efb000c6cb47758006362a3b9c0031df91dc60018de88edb000c70d4767800635aa3b1c0031bbd1d860018d9e8ddb000c376475d8006338a3adc0031a991d660018cf2804b000c012406f800601ba3a9cf7f0e061bea2bfc5830afe15e43cf47519bf605840ac8b9c8e9f09944aa474b887a23aa10bc0ad042d002605680088e9314447b147478b763df23a2c59d1b6d1d062cb8e0e8d57170c35546cd8a261b3239dc11b02e51cc608d8f2a810b1664042472b8a663eba36ac5111a710bf62c786d481d7041c0754059858a0162040c2fd01011c962e68e9e85270e6c14945ad9cbe16b2355c3971a290ede2dd83b68c770ec431d452f96461aaa1b0c52f06c11c7e2cf88a48e07164c76946e18b263aa236dc58f1d911b562d88f8c8387000c17581c31b2103ae06780ea8d9f03546ba46279652189a0ddc1bb04f91b2613382630fb11a565db8b2b02aa3082322cbb702b62caa31ac15115c9187e0a78bb688e73ff46e784728bd715d42bc83d68a43045408985d88a3305640ab8ae689772cb43818bb8891b3554367871486b73804706835a868f0d2c1a38502823b0f1473a40dd823a03f408083cf01b9121e2628dbc890b000c67343899bce0e341c4853d1ecd0a7614482c50539120e166802d016a044c31543eb804e029431443af807a0fac1ef8f348753123436a83348747000c2bf85e51ec2071473242d5800605bc671428b8b1a16646ae403583f6091401a426d96da04fc5544217826a18d478b4081813e020210ac3af0ada0ea20c6c00300de360c0e185e68297146c2658f74810f165c7138e9a80c3130c2b0405f9c723dfa01ac59d1d4100ce29b8086802707ec2f5400f8b2e14547138d548007004c0078e87000500c6808832e805f14b41388f4680230a6402f400f801e1d4c72f876d00221e84001803100662d4c3a04011801e052c2d180350eea1d4c72f876d000600c401780610e81003e13582590022003c0984035806600d42918486822314b42a9406181d2022453b405f99a23684665405d8a3235ba02dc59b0221000e0c6814b0026017402d8033006a017c030878105aa11fc2d1828b0f1a1e1c24284870006142429684a509ee1d2c72f875b19a21c3c36e889e839f04d40998a76831b073c3a5818d0f1a334472f875a831b004c138814b0066352c0c641cf803e004a0c6c75b04da370a0a5c14b039e1634290818d042e397c10a875a842f073c0a58e5d0025063629080130296073c2c685b100ba00d402f861f0e1a1b2c72f8251031a1e043ae824504c6085c2ec418d9cbe187c3838cbf0026052c0e78033006a12ec24284830af6146c2918645031a1d6468e825c831b187c38686cb0026052c0e7858d0b6206340a5852104c6017c02e8e5f04a2187c3868013039e16342d88035042f198c12281fb0746085c1d28a2e8c8b3ff43c344bb8c3e1c34365814b039e163400985b1094a175c122861f039e004c72f8707197e19143b084bb1ffa1d8a30fc14b0a42145c30f81ce8c8b052c2908517039e16346f586448a431d2c0a581cf1cbe1d1c38f8e7b0e1a198c46241cf82961e24743801282971d140a581cf0e9214946b9414b8d921ea40e787750026148438c814a8a431b2472f876d03f61b243c687a91cbe1db436586950e82097c33185910a42229234ac6c90f1a1ea40e787751cbe1db400985b10b2200cc01a82550af614847bf85d9094a2ca424289db0d29052e01780351ffa052c3d38ead0ef909b6136875a8d9309ac0e786c905aa1dc42928ce08d93004c364826b0dc21c9436d827b1cbe1d6236dc05d006601842088b291cbe1b6c61f47258b1e00c4019875b1de208943c3823f1d051b8613586c9006200cc39286e101d21e5a392c72b04d61c940c082030d92017402f82510e611c9613d87248e63) (q (ReplayFast.packedGroup 6 0x554579435d827204d45a042d7817a01ba11fc435086615147814227980e31bc21f8c6c844b0bdc2a08350805709ac01542138d7e110a0e5c429099d07260fd85bd1fc5064e02181b900dd00ae0158258821b08fc2f7402b821a04b472f802b0b42382c1018e2f0b8e1aec1c881c8821b1684302819319ca0f747058f93025a00ac30184f719d23bd40e5869d08aa0fec2238e1d021a08943f687e704261f7a112c225061e37643da42259df21ff44158825101614b42dd8e28842714b43a341cb9cbe33a445d41938d3a080c0c985a10c0a089c6748e5f0396382c0158ef50c16112c67b8f93025a10ec6d484a5123a1b1c34182d7044a16f41ae87e30ffa084c412435d9ba61f1c3e287d30f920d743a442d78c160b5a0c9c5a10c0a089c2258ce91cbe072c126819319ee382c7c9812d00563bd4380842904060b5c1bc83b50a5a03921dace990d761c7477d437981ca14b43a387f911da24a42a688aa85af089416b42138a5a38a2086c10d06f22a4c1098a7486f305140a18b4486eb01f412a8335840204c2181c37906ea01ba180c59b0b3e234a11fc5c907a61a8c2f282bb0db1089e2d08ce91cbe072c126819319ee00ac7058f93044e08fa16bc7b30f861ef43da852d0b7a38a211fcb7518f230cc2b086da844f16847058f931cbe072c67b802b1a8e2dd2112c225150e30240a28b40844b0cd40a083b4839716846b385e883933e1420b41bb88aa1022015c5a1037600ac1248227044a08842f4410d954e2dac09f8c0c80571b340f381bb0b42382c722860309ee3c0c67486051dea1a740158c2f14822aa47fc8b6d021a0c3c0e48217181e04fc0e5882510561f8c3fe81fb0b3e16f4296830107221bba086cff916da30bc7228aa9021a06040e58c0f042f112c64541cb827e09c43ec410d9ff22db47228aa9148210f40e58279181e04fc08687b10f861ed43d982170b7a16740fd8f1e839737240d5c271109d00ae34e85a10c0a06ec7058e4519d23bd401581ab039611541fd844704fe3cfc3818cbc839716847058ce90c063bd472281bb0d9a00ac0d582550b02335412c812d03f23fe42f485e5047e09e425281cb1f161bd414c88568397072c3e9880105ae1f9a0e5c745116614a444e41ab861e23341308824805716843018e0b19d21b3434e860503ce06ec72285050dca0c3c10182551ff214b42c0820119aa00ac2f485e504f2129408886e7035607440e58a1d180230e436f814306061f8a0d5cab9158a2a2c53b83a502821ff2015c02b087a115422983fb088e3ae413f8f3f0e261c5454a8ab915822a2c53b8a7d03560b3405a8141021a00e46cd471583a23112389cc4703a22b32372c5a11c1639140dd869d0c061b3438981e70a0a080c12c852d022204b437386e51a7632fc306856f08291c4e2d0860519d2382c25287031ace1792381cfcb1cce11542238d11157230e40e886f5957230645bd8c3902861b6e10987b088e30744238830e8dab066c0f246cd84b216843018255040204c403e83c88d672f445f9854f17fd1a762d08e0b0d3906ee6748e5f032609340dd46a38b923f642f2402b805a00ac0138a8e8d3b107c302466582ee064c0f781e0846f16f411b46619e5a005479e45db8e2a1c4c363448f8b3e33c21dccb8b1cce32ca19ac97716cd0c3e4318335111616f41878e5311110c3e1c8830f066a222c2de8ef520062214423852d1fd90c3e19a888b0b7a221c187887910c6394c1c888890e96400c1228846861f0cd4445830f111216f47298862861f0cd444585bd200609ac345884710aa218c0fd87bb1c8a3fe407489e307222db453b830f027a1adc7d2439582e205bc1dc8395080611642b443b982e205bc3b9839507063bfa1adc385070612142f6855f05050cd626c886d0c360cd443c842d07710cd62e18ceb19de172c443888307c60cd442d8e770d461a7c34e86d71a761bec700885506b63fec44284d7091e326411685da86b712942568f9511090cd6677888707c633ac2e58883072e14cc1ad82ad10aa0cd437a835906be12946ab88848c4f06b46cd43b990b635b435b86a119de221c2da839701f60ee415687651105162e2538dd28407162c801868b1c26080c6b488a311a6176645c82f1109e1f6402e812f1f6e1a0a2d4c26b083e181a2c5c5a91cbe162c1018d6911c635a410185d91195162e1018d6904d63bac72f88cb0fb2237c45182f106c6162a2d4c26b0b52168470545a99ad2080c2d48e5f11c516a66b48e57040616a42ecc8b90bb21f62101c26b19d2080a2ecc3910c4d162e097816b0d66105a1dacb41028629ba1cfc2450b6e1762101c661073e35a41da886b030209ac2d08e0b11f6080c4038f090b1519861da820304d63c240c88259025a0e441cf859d0b4218147058d69083e1b5442c87c305323e9c0748fb8873f09ac1da85a11c1635a44458909128620ac13080e901120e7c319c12d04b10ed63ce8d6903f60ed44bf82450b6e35a4135882b04c220ac101894301d233b44e887951459162e722819115190ed63ce859d08c61b6c1c8858b076a2ca412285b720090ed63ce86db072206042ce846303f6080c6b4883d201e098410c86cd0cca19842528d330c66371c2e185c1124a0ed475789888b1735a4345890d0302118c38186c70cc2162c01a82610fd91b6e3ce81811ad2) (ReplayFast.packedGroup 6 0x97c1ee8991129a165c1348d7b11be2244668870d0d2e198c10a83ab052a15c410c817d12f6148c6c0447f90b22cbc187428f85323b4210dc8a11bb223420a5c14b0b4611fc10d828e8ad711042fb86bf0ada15ac72a45f78bee110203fc07f03b504ae135812a827f04fc6114641807e1c0a236c22f16c904ae09582731f060f14210888c827f2e3409f8aca867f10847e9426f8a1234fa095c12b1196152c363902505ce0cfc3b4846708d211b4015826f0322298c81386408d8f152c19f812b1f0215dc27c84690d8e218a095c12b114a04a44628f7a921b2ddc559813917d123ae5f08aab02722dba467c8cf11d605740af8ae891d72bdc0b08b92919f2c745d6815b17d117fe2ff8420844b0aec11248a582562314452454f98d62df41088c3a87870a2416282b0834306b40d0412b87860b9c19f88c51e9a04ac20843c391160cfc1e183bb118a3cc4820854f084217fc12948cb88420cfa462c33f0d8f00ac210433f94be0cfc36388c505d63d2a462c6c7067e22960958f7a913f034c7e94879950a29f40ae8ab28f772ddc59e815d16651b9e622821117191b1e3a4833f05ce1044094812b82560a0a302c0db12b10cfe302833f0bbe10047f04619992a2edc0b08b2a8c0b172419f85e3050610040b980bb0c8a177c12983bb19710cfe19f802b0f75153e2a783c511150abe16382ae896f143c3734477821e1b1a1edc11b2065002609f800886a718141a942fb824240f2149c2fb0525003623b800c875314cc1d442af81620aba115c0b704550cfe52f833f078a32e219fc6190b92100470284b706860cfc1ed839d10f112de2008e050b9212dc2f08282896f03e412983bb096d21e66ba88788c33152c452889f0b92231430c83c50d2912de25b8c1e918b10dc65c48c1826a26ba45dcea31bdd1d4601e875089a3168c26885e691572dfc5f781391575229617380c90719227e05f901886a7140427e8352845b08bc1168ba0911b31cc5db822f19290fde05883f6911732bc6808c6091132ee463a822f192d221e27b81e08deb142477642b7958e2fe409a8c1e82f73dc437a4045808a3cbc15b817a8aab34bc2aa488595b229a409c8af2910737f461148799bfa3082436cc21159204d45fd486385d6336c26b485b8b42180a0d9c1b30c351906320830e8c7f191c30c426d84da303a0e7cdc1039e18fc59e41418286050453b4855805610923a5c937181d0be61178bb683672154227842d05f206cc00d874b02a91e0e5d2815718b51d2e3b28e210d6201942a3878287d700046cd83eb058a291a0ffc1ff0049187e7b88282881b17147fa42f99cea215422782f9085a3acc00542f98c3e21542268447064a0b8c2168cef05f21d2c050840d023e2154227800a90af04cc0a08bdc90ab33bc1ec4847820e043c5d447bb88421d22272c59709c91eb64dc89ba8dcb04e409d8aa88c7f04fc54246138c2618fa359cbad174608b45d446458c8a2fea31acc21191204dc5fd418d818606322a7c7730d66053c37286350a9e2eea3d5c7ab178e2e740ae8c168f571eac5f4815717251eae0a98e468f53054458e47a791ce23b439588f28e9332b462f854f1975187e3a48447089e187a3a4c41f1cc2187e73a861e8e0702f40c6461f8c3e308231ac70317a1187e30f8bfa81f31d2407c863517311d1e3a38c208f472e2c610813317f51e86264806e8f3b2e0455f813917e11dce6128c048ecf055c0ac8ae08437086c72440d99cbe0362196cf81064d0be6192801d05f20cb23a8c039175d0c9e27c8501064d1d2e033806308191d2607c8b908e8f376c59d813514e51c560958250881f01b420747139b8a267481689970266266a302c3c10c091bd638986f516851c4e6058143028229ca37acec715111626014802d004e29c2026c18b009a1622151c29500020a8c70146df845e08d4624400b80161bd20bdc17b00490fae01680b507d5184e05986128c7f184c05b86de8b1311b42c443eb859a366a04dc3eb0c7e026a381cc05029e2e920aac751163a305c0aa8bac8e0302c40528b248c732a04555815f14cd0fde32186391e890b5e01f82d68017002c1fb815902ae2b7230bc61708691bd65e38b0902b62e72377c03f017201ba309caf90c262c3a376c5090b1a34c2373cdcd0b2a3aaa372cbf31836053c5d8447988f2149a36fc0a91601190625884a71119120e32084828db70f3408146cd805a390231ec2cd051218f22bfc4f90a020caa0d0cc4b034231521e5c3cb0afd1b1e0d48f4e8d47112418e820a8b8f0e442e346838b9e0f5a11bc245046d19567408ff0896b09543498f090ecd0fde5c78bbd02aa2bb2005c00b02be054c0ae8ade801712d40a8814f15c500161fb83a5000a002c31e450b94ca2b4c09c8aea89d71dc41eb438f995a2b241828ca0870b29ac1998abc86b70b841c7430786b60e0c1c286ed090a07d4141418987f636d20c3c50b0dba12441838e230aa1022e2cf84ea800700fc001404781d6190c31c86550312061c02380070115181628084fd06a1166e03e81e288f700a475f434588f60d12076c3b3019e03b22b0c129081115361c8836c8a5330c4633821116e5133e59c8bbd027e29fa221c52d025e1a1a0e4c3910391105e0748181169d0f4e6098b7302662f921dac17b03350de614c8779061d03e607c8b99029e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8642b813b178d05061368141151605145a34137826e2cf23d1c7a301ea21b23d2cbf7158a04e45c247a197162fec09d8c888dd7222c375479f87f617ba3c4c00d0bdd1de66188c59039a2aba07ac0f701ea1b7e0318f48845b1b7c1168ba68eef2e1c0a28ac68aeb135412943d58aea15e41ea46bf954a1afc5ed4755970e1d54658476985a60b1c65243c7878e36e23abc2c9059e326a1b4c2d306d21e94360471f88020ffc03744c7898e1e82384c9a5140d062e0df818a8e07414421746c185a60fd235fc13916d1144e5b28bd702722a820eac1810a260752222c1391705007e1af84450d821afc69d801e84273954109405d9a1e0172364c2f30ca919b62108c88873f164c1cf409595fa02543d1465d8cda1972335c66b0d92099442740f38eba09f204ac09501e6025a375c6ff0bf11b1e12289648d3316342cc88bc8027170c00946878a361592336c26504ce210a335c8e504c2225232ec8bf04c221d2329c54303c513267e98f0510d90b665648c89028a2e2a159c5410566131c7e04197832e132416c46258ec21792243c06f0eba121a251c5430332128a29fc53f1e05188e01581a48c2716042f445dda04617922edc4b11ba5175e3c4856689cf07cc27386eb032a12944438da68b2b14f40f98cfa8b131654384403b8b2e00ea2bfc54703c115c64ee8a0a8ad7282c46089fe8ac32db4607813317b9133e2ee828286bb133c1ae8a87026629ba2afc0370135157617585608a9b2f645b38139154508c65d68c690462313a268c4d11681135600082950afd0f7e1ef84d489ff01ac031838c89ab23b41f4890089a32b440af8b3487570eac60883ab1782057c58144cb9bce15740ed447f82b2057c5e1447785ca064a218cc891fee317a20bc41702a625d220bcbe702b22bd2203c0cb0abe10c21efc3e307be23da1dccbc71612057c60b43ab87562f8c0a88b188757054c0ac8af086f3325c0ab8bb886e30dc41bc837104ca099c42243898b3200ba1c0c5ed0bd2168c76a43798f9a098c3dc437190fe207c13088c8861f0f7c408430990060f8c3fc4215842a20fa16bc435197108163f487dd0f8a08143f142d1991230840a18ac8859b142428687c0852f20fc36487c2851f165c45c4243976a08d462840c5818a3ad210ac215100d086e2d88d250bad07b6296868683432c1c0b08b9a833f13ec27f856482fb2f9c5ba8139156103e629d837101f237420bacb7317ca04e4557414d872238ea05fc0bf0711052e16382cd19390036015800d0257108452f40f983b60d42048c3911b310036006840107fe09dc04840e9808200fc0aa409183de1db416b804102a900ee2cc88ac803f32fc66c40119caa1afa006ccef04be0f7400f800d04d20e0407480110076159c1ac856b0ff623bc43088ad202a0224311403b802203a41ff85c9003e0e040a58269001a0f7426085e31dae00ac134825f084e0ee46398c43042222c42038840802303a41c083ff0b92007c0a5826904be0f742cb803b0ace0d640a6801101221c3c38684910d2e337c461828f113500463f088170f9a00443dc403b81d20e041ff85c9003e052c7e5802b084e09a411084010ba204ac12f83dd09aa178c76b8b4b094a0ee462f8c73188606b4087821108ee00ec33681930cba028c0f640e987020ffc2e4801f02963f2c015842704d20884200812b01f2159c7bc80e911f221a445b8805128202240c08ac715220f140bb8ef714f62a5c1188a9e81d300ac7bc858904d20f7410d817502fa03a45ab8b6117122de453981af05a202bc1bc87770486197a0bec59f0fd61f04414818107221e7a0bacf79005609d41268ef7000605d40748ddd1686056456c41758fd61f043b7882881f30ffc2e4801f0702052c015842704d210042ef8ed702ea23e443488b7100a2504044818115223f8457e8f93065203e20bac3ff0b92007c1c0814b04d21304252802b084e003411083dd02fa3f7c45088d911a209c42ed40918c4a3734187403b98e6317c62981a1048e00ec335866f0ca6067c0ba81cd096e2b2414b83290122031406086130c6105f63f5854d1051053634c8ea6801b172400f822100560ffc12f83dd04d205f41c08427029a159c1ac8f7902963f2c006886b100e22e447d89430a2e334404481810e1e124432d898f0615003610a830910b2213c3ab830f001a04b455a43098b2e1894387870d09221a5c33183ab11a6228c14c808906110eae3bc83ab121108563e187d90fda0044415414b8b46146c0a58f2309a105360158427029a21ac45c8cd11b4215c20a6c4cb1dae129436382150e0611fc31287110c9203a420b816b029a242210ac2150fd915c625284cb1ba6250a1c0c01f0a3e0e046d343ab81d206041d58571202d0e0600f85e30702410414143818a3e0e041d0448f81d2234a0bec22112a620fc4728eef112a123c213890f02fa1de47bc8b1e891f20fc4a983dd1ba2123c493470391462cbc46946c7920e2cbc4b64215894a132c597882a82fb243c4a98fcb18ee260200fc12b02fa1b1c10a8269003d08560be86c704420852363c02b0256097c1ee8991129a242c2cb85150bea1c3434b8391075609a46bd417d825605f41348221042a007e74388b310ca007c66845f783f61c7a10ac269005604ac46e894b106e03a41388b7301ca2dd20bec02b0256) (ReplayFast.packedGroup 6 0x35c4233800508d2135c1528066812701342104079800a111400284fd09f2158c4134067800a11a423384dd09ad0136026844914c10136061804d09f215dc76c404da09a0132027c00509fa13e4825404d809a1354212404d88be001427e846709f211a40628f710aca135c81280e4806f116482140059d2215f42bb8005006e179a002c04d05d6297c0068005025206ea026d037000900de13a8005800a3a42000c00108ce290c53189b508e2287a002ca5f000a00342be8577006e049410f80ed009900361fd800c809b102417585e6806f001401b802b1b1100de026857d0aee179c002804d05d6024c01b804f00020a5428084f91ee20cac033802b00020a5428084f91ee20cac211406793d20014033800108ce101403c875c809f0014026804f012713f423384f908d2300c0df8565203500de033804d000a024c234846b01da003416e80370002283c52b8a1f13ca280c51e81a90906075a049c04d000a013e17584fd09f21594049804f0c120634026901d000a019c234846b087a0fec22382dd144200040168a0d1472277c08783ea809b03b4234846b000a003416e85e3009a019c000829508ce3ccc5138e3f104503b600280c3888e298201bc03703b22882026c57d0b06119c2bb81bd043a0132002ca5f00560014210404f809e282405b8a04800b40a4002824f06b2019c2be846709f211a42bb85e50ebe129407881c50db236fc1be877d0e6a40e439787290e4e16fc15682ef075101e6399872d05321c9a002c5770afa17a4091843d000a379427e846709f211a4061900d1ee2159403c86d88187174421e8a0f0002368c52e40938186284c0d38a14806f00f401b89be800b000452e82cf00ce17440008a5d14ae279400289b480f319e416180670ba2000414a8a5d13ce29344f280ed13e1019e748809300ce01e4006857d0aee09d42ae85e68127019c07782d102560b44077809300ce40d4672825a85a303bc033812501260b9c03c818d801a1022095cce509d5024e077857d0aee024c2f382490255024e53080931cbe04ae73380668127019c03c857d09fa024c095800d0c2d024e03383c10bc601e42c184f9031a0f1442b86e301261084196418d80ce01e4219832906a5024e03382eb0afa13f427c85770c5e24ac0c6856509b63ad4049801901fe1eb2033c0672051096e51f8a0a80cf019c091c2490f29019e2be85770bd203bc091806700a603243c08de4824701e42be85771eaa17a2077c0ef05a2096c2b840ef805601e421040c3942628a203cca61018601e4077844709be15aa077c57d0aee17a429c8123018a3a3c07745398afa15dc03c80c30b0604ac1688713089215d442a407980f2111c52f407980f203162c2825c80f3030c0628079142215dc2be85e509fa13e47b8856509b637ba062c57d09fa119c23485770bca11842f482e901e203147e486d889d72694384899d027a27ca26fc2d10afa15dc6728fa90bd1030e2be8577089e17a42c2827504a9025e0618317012d0a9627e84f904ee341473982a489bb13f427c85630506404c2b241cd956630d40e68c5a887f323c21f8c90870f0d0c1c3422d845a3252251c2f90d65125629c8686890307bc36a41838a36147c0c1882f0acd11e61698756888b09a404d433f81aa3f4a193cac3088a2fd212dc001052a3e4c7d083268137096c04d858504ba3dc47ae83c91bdd096e04d833f0902025412d857b1c1611e2240c26b012911e657e809709023b7a1dcc3b902b2054c57b409588420cfc04a809b0f420bec31a4095812a0cfc326443995fa025c24083c99d460a0a04ac33f012a09dc3d1409581360ca41e4809b067e025421b82f70d250cfe04d8f5d067d0f6e30f8e3702a90cfe04d88bb0c3d026e19f8e19067e1a1404d87aa867f026c12c833f013609d4289890d04ba080473587bb10f204e41178b9286f70c8423c434b82363f4407e433f8136073a095c9d3133a281c0a289ca8137026c2c2825504d604aa168c78b14150a964b785628137026c168801b06f6341473982a506ea0cfc7098d6909c210dc21a8eaf033615240f2433f88420b42152cd0505420cfc1a584371d5a0a94210437b8136216c04d827e854b384c152434b8a3e1d947b280f909b90cfe2d4842285a3026c3f482d1013709ac210809a85f308bc422409b867e026c1ed82751119026e1a5833f04ea09dc7398d0501361d9426f886905f21d242fc8c731966174c65d42f99ce634143ba861881370cfc13a82771ce634147ea8c9518e621a465982f9022e00845c58ac918be2cac65680290e0206b41698d410136197c356833106be10e481842f98eea0be21a5c26b06961be4211434b867e09dc7398d05069614e43b2886d1ee635da1a5c33f04ee39cc682837b007e3dcc05d852107b63d7c03e834b10da159c82081e1092a128c275843486f70cfc13b837b0e76186219fc82d067d0c4e18e83130a050cfe135833e826f15843f08137168d21fe18f838690db159c761856490d33cc48204439876210e237ccf6909bb10cc7b2843681f33ab417b86f901f10dee0648567033e02ec0328067086e10d41bd8f9b0a361372431c4210c891a0e15d868288ff11fc582486186660da242dccf702810d5629e875d06a9215e2e485a110b600342f4484598d208d462547e99faa0b623f1cf6f0281)) (q (ReplayFast.packedGroup 6 0xfc377871f08622b2405d8393011d0b9e2a485431a05058e07d8162843b039422e4057885e015c01d408b8896111c04541cd808237820b6c21d0b8a172421a409584d6181a01dc7fb1cbe22b40b6893904ca00ec04a893b1dba04bc490826f09a61c1c49a88ef1a663fec2d5891082db09ac72f8095127609c4456802b1c26095421789310af6091417e8d711269025672f8cef1ad224e43fd809b1aa624d4381842f0b1a17c404a8e390109025621780570e06025412286151f6624ca050c7df02da23a40e6890501423a5a0b6c16d12060b9c015890085cf0c4418d88fd05ce214a18dc16d1c26240a173c7df02da240c17381fb1f0e091447f87450a3a3e620e6c16d1ad2240a0b6c1cd120a0b9c0a388e905e6397c3ef812f1cde05b218bc6c50dd206540f3857e8623397c44c41cd862223fc0f9831111fe0c5c28d84f710a609c472f884b0cca24ac0e64317862223fc189c84b0742379c0cb431183ae1f7a183c0e508b50b9e173842319721f7c1738307081a397c04a430785ce108c16b42e790a6400c01587df1132026c130826b1915084e1c8821285bb1df43ae856481e70ffc006840101e5043e08788150b6a20f2168ccd11b42176a163c31b0622048a15ac58d1bd90ac62f889db08490a9622380e4836f06dc7cf428f9e7e0a0a102c0e5088e101420183fb1cea1db414084cf050617841028882847b0c3442f4205847a08720b6c85319a222620b1c5b702c5037606e85e881cb022c51b808b01ca1124015841b2006080c70982a902da0a9414782050fcd0a3e801828f19462002152c26b0fc604da0b6c26b1ff1039622f816d0056106c80182031c260394102828f840600ac1478d551bfe200c3fe87c90ada12c41228eb0851f080c2968d3682db00ac20d900304d610e47fc814081431c5c44088ec811b38dc141400980121aa2045c08b005e112421e842505fe0dbc1bf831f184632d45658115015a05b43278d93011a01cc03880a11659096e13482808003000418942538002155a04bc001012d0256000809481f3000407c424180020f1a06cc00101b1087e00084ca843b000412941ed800212d206ec00101b9076e0008346838b000434940bf800202fa03dc00100f506fe0008fe0832f00047ee418980023f5a0a1c0010b4904fe00081da82470004281408b805e1094224831f184604fc565813502862ff46458269105900be017845f085a3e7467585c5031100be045842508be00bc402812313b620ec1c8883f106e3ff438c87170d4234ec6e38e990fea10a440983e1076e3072091c83f13b620dc2968805072233342de87171a76104c72184f10de21f5a078c7c319a21f62017c425011603c422f802f13b60e4407285090e82065c2148122832f1fcc72c87f682471dac34f8e87024620f2017c42513b6109404580f108be039422f8197085214242cb802f03771d043fb41979c86165c01788150fb2170c0fd829709c903c6403845f13b6397c07283890f91022e04580f108be10b47ce81898c9a06ec72f819681e333bc045c08b025e0624078845f085206fc35d871d1afd06fe2d58e9912310626045842508be04bc13781ec811706fc04580f108be10a44a989271b8e1adc4c98e5f0cc6254c4728245043d022e0df842501e217244a98391076210f44a2818911ca3bbc493859f05e6371c04886b90d6e1a3434b808b0cc6254c472859f072207ec742898b043a07144c8421d8a3e3bca0e2c2cf05e63bbc47285d10f5e254c0e283f50d4e1ab433e821d06c23c74120821f8cd617da10ec28905610716000810502d233f45a341bf81e2117c2148425037e087409781c51d321aec3888ec503d90716097821d123616ac35d87110d6a21aa0dfc0f1128a062409781bf0f0e071474c86bb0e2234b473d88d2837f04bc0df85971d321aec3888ec51cf6237a0dfc94d0a1206fa0e2c1bf0a1e250a0dfc12f123622e42d58d0b124103c621281bf01e105ee37d836a81e3117c078817b038a07b64ed80e4838b14b409781ed125a25942d885f282f7075c0bd89db0bf103c60e280f10d5625a20e2c21d038a1aec38886b5112621dc4bc886a843b16342cb8950837f0004212845f087606fc28f853b1de60c5c07c41c5825e3a646dd892e837f06fc22f8e4301ca07142968443125a22fc1c885bd1fd907164b4895311ca0e5c0fd85c3025e167c20c84150d3e1adc0098689130212844c541bf88be03940e281d71c8606fc15a892e83af14240eb41c59c8614240e281d78a5a04bc6a241c5872e06fc3838d331d1106fe7628357051d06f608181010032018c05041bb8eca151c24081e2834f03bc12e41978d620f24710418d8a2e14543d9417b8b6216346648d268257353c0aa40bd82a20cda03fc001017a01fa092c52b1ffd048e74a8814821f16c41d6410d821a105c5e2815f160d043620b8c1481e3264c7d6895281df15ec30940ed8f3e1e22062c395060d024e2a1819680f30b1c1d7406787aa0432027c597099901362bc83a2808b05ec31a40058b020112000ca5f14c20014033809300f240d46018000800b01340028079009d001600280c39cbe026a049c26b012501e627c857700f2180c049407980ce0014078902b009a111413b8b0b0349019e049804d09f215dc03380790c05019e049804d000a119c234857709ae) (q (ReplayFast.packedGroup 6 0x107c24d8f091cbe064401582591c8a3fe415082a700d2026c3bb8c86810b16442c9858f115d01be7338e1901c9004672a817b00210186079800d07fe10042f1803f1e0206e2019c05704de0c22016c033005a23b2019c03309b223ea016c0330406018401988fb19de23dc47c858d005a14242da83b1028e00ec1ef817f1d8a0ad4479870d094a1a84155849c80c30ec401988fb19de23dc016876511e612b43d340339cbe00cc47b802d0fba225c122827105fa126447887171c26356c04288f8806700b401588f91cbe0e2444b402d805a28dc47a402d805a23cc03788f70b6623d4030803311f6357c0a388ed11ce14cc156833909cd00ce03788f7006623e2030c06100df23e447a8dcb11f635fc38b8d5b10a2334472f889680c300b447988f900c201bc47d8d7d0e2e34ec69387dc80df3d9447a4061807623d447683d907be03ec31d8bb31dca347a019c58d005a23cc6be87171ab6138c428402d91ea397c01988fb112e0c4c01688f70b26141428e88f910a2098c7c440338066173c6d64033806623ec027c5cb1b5900ce01688f7006623e447688970b2634a2019c02d0a3a00cc027816f00c2025422980e480c314741d0404f809e14dc105806505b9013e29b838300c100ce47687dd11ee00ec1ec809b1c0d00b601984c1005a07cc2eb884a808707fc2b3846103ee07d403d402d83e603142b3400f8a5a0bcc00f835f017a16aa001c2bb07f60f741878003001e1c9441e8839107e14240bf8833060606ea007c003061e0ff41fc83fb1abe01bc00787f708520ddc0e1853b1ba2067c1a685ad042a07f4120400f93b6000c6af82bb07f620f42c883fd07f20f743f6800f03720d6402190091055003e15d80031abe0e4418787ed05de20fc1fd883d0b220ff41fc806f07ba1294016836d10561c144198465001e02440278e5f04121f62016c56f0b660db441987051055000e0018453089a32e2001c34f046600b41fe83f900de16c415d859107ba06e425285d50dfa1bec69d8d5b197e38544ed83550852000a1aacdc70fb5000e0018dd11afa1f92119c02d05760c3c1ee823313b61faa119cdd91052146c189402d861e0d3c2d882bb0b220f741aa883706e610a40018831095a00b42ea85b904661bf21b9c34f0b620c3c1ee87f51fe61c643658e5f073e1f5a1aac2bb1cba0d3e18782bb07f63a1c41d430f9ab209ac1fe83f908aa03a414043038852000a15dc3fb07ba200c15d88070856357c4008d69100a18540bf87fe85770fec40185b107ba09c418188050b1a1ed41aa85d5094a0c3c400852d05760d3a1aac6fd1ab633441a7ce5f0f910c3e1fe83f900de0c0c402856706ee0df43f78d430fb90c0e1ee83fb100609c41fe83f9061e200428e830301290c3e7718e130ff90aee2c985b11635000e15d800280d320943e987bd10021dbc3f34015802a01a2079c01501e50c0e00a835485bb005416e4205802a0812175c015098d0b5600a871e85230054312420b802a121a0f6c01503d9031600a80c483ff00541ca41c3802a0b52026c015009906fe00a81c2837300542b44109802a1df207cc0150ee103a600a876c811f00543b1407b802a1d82037c0150eb9015600a875a804b00540124053802a01ba01fc0150909005e03d80f8802b2fac02a8053002a05cc047401581d2042400a8017026200fa0c4c44f08aa32e20adc52d0aa900460088440823f32d44c68caa81c30cc41c640438a220622020c5350d9100fe01f804100862ee40ad8bfc811f00fc047406981c207fa016c5b11dc21262001c29100063e5c08f8eaf1ef63abc0018f97023e177c0df40039d5e0bac6a481b90b9e15047df80691ef601bc26083bf005a0dcc0018f6d097501a61df85790a8201a41a6898509f6082a034cdd50af23abc03489830ab6082e300840a80d33abc2a0806904160bdc2918122805b15e4016834e85233abc1758d490372173c2a08fbf07fa0c0c037809d069d09be594830e83130e4417883a682cb059447087d50312026c30d826e831305943108393028e1c943b288a7117a235c156861b0c9a062404582911a9e03ec5d7439382ca23843ea826f8c42238c097826f062617e21bfc4c908c105960b28202854b112c152436f8d721c6c316841286d7044c059862686c315240f14357835a06c42a94353887e305a1a3cc170f522fa219dc0bb02f1036606c903a863f111430d424b85d2018c19d825309fe1a8c1a08122808701045748043161a08d458e414b8296301418f8ba504962f440ae8c5a8497318462f83470296301418f824b0842107c1358d690056382c21a88690bd50d1e0a58c05063e2e942908b1102c2316a19bc0191e5105b62ff816c865b0d0c05f431f84961cec62d831117a202ec0af8b1086370c4408d8e7901f90c4606d8e6a8497092c0a58c04849731842258c5e82971e0c6fc814b1c6907361a1844905c202fa0a5c0db17a2054c62d402f80560fec0a58395018a00ba0a5c0e907f60734084c44b007e01045f5864480f7147c29d807b1ba1023e020800a805f00bc230405991520c3445c402d877e0ef41cd839d07760ffc2e484010c8200341fd83b106620d3427d82f70c0614bc20e8cad18be32a46508bb70ea2052c05b8059005a19fc3408d93011e0674028810702122e2c639824b1f45023e200800d07fe) (ReplayFast.packedGroup 6 0xd740698081182d01fe10f838706860c7403f4081829e04d453c406f80d2015c015808101a625cc08d8173017601bc2108c92810334142e88059119e02ec0bc81731eaa4104082817d065a23ac0408039010e29bc54e8aad005204ec169854d04ee2a640d680b70105021e01c8027027a04e4058854d16e22d6c13b82d316aa06b4041c0fb1eb10206598813914f101a603483291ce63414330811b119d01a61948081021a002c03481010dbe040a040c0d305f6002a034c05900d2002c1e283ab00de0204041802b010e054c0ac8acf15e600ec21383a506462bba043c02b00160f141d584d100760e9423f842706462efc0af8afe810701a460b8059010604cc0a88ad68107016403483d3010201bc00583c507560f3c59c80830b420372041c03b084e0e941918bde8103111409b406f80d2073c02c406980b239cc68280570ba21724015806f001a09d413b8e8f0bd2168c46783cd0e761dd4060806902ea2a6c44288ab064e1e745ea876902be0ccc0d681170abe2a0a034c0690762016421382ff0f4a00ec04080e7022e2cdc56a815f16b5020605180810a162f240af8bcb10c22f32040c0a3121a020431c808307ea0b245f6815f1641020e01380a30d5e1aa43378d93010e06b4041824708f20b240c7854e810f2f4c7a28b5e81071ab40d68d4104e21e62040c2d30d820da435683850042144c0d6878c80df015c015886300ae00ac02c873b0182108441a88850d7e057c5418145167501a6677805680b3397c02c87b90f9a334438681fb0076165c0d283911d0a2064034853f104101a602c87b90f9a33443838cbf00d234ac40d40699cbe01a44108dcb085e1f3412281fb0c460dc46d685cd101203ec02c87b90a2e16bc0f98d630626065428d823b102e1624333406980763a2c72f87cc80bb003c3fa40118a46004202cc623103d012604b834110fd001e01c81a9042211ec07580490c86001c8244005800a20aa018c07b01ca023a00fc00f102600c43fc401388ae0392002c013001e20fc287806f000a11bc180801f107e0e447fd8ee90fed004e1018005003e11bc4ed80690842375c33580131c3220b407a82b6802701bc5c3829f1dde143c02c4005801e004c2878005012201bc040812d0106017442f4083825a143c0c0826319a2021c38682f30cc602f2040c06f0026143c002809108de0c0404085f50e1a198c0418181012a02f60fd90170fed025603780130a1e020418640838a1e08f4040c25f04b101765e786bb0e220252009c0050122249c0fd8895030211bc0378301107e3bbc335857304310016048806f072211bc1808463000a264444a81fb0026262c2c585c11ca1004e44a839100261adc74e883e802719ec0098dd31f8e25a2002c46f00de0c041c88091003e017405e8cd10e1a21740378cd10e0e34cc387865b0ca2129413185491d3a330c74c84f3025a075412e80831066080404080051f8102f60088505012a1c1c699879a812b2484078405d812211bc0378301012a0e4423180bd1126264c13185fb0ca23b9c252805d1d5e259a05ec39108c612c43a940958722118c44889910bf23344370870c8123237c3ec806f1d3a1aec388832f010b003c472406f9172007c0078953100e21ac2878921025e194438384a51a6636ec2d5892f12363abc4a384a71f2a253202ec9bd1311007e237801f001e085200fc05d003e080c335806f11f62164249890e80df144403783910532196434d889480df1e4c3c7886b12a602240c0812f202a1d3c38781690922196c463822b03a5017600f805d10b21944007890e80bb123402e40418852010202ec01f00ba080c4a9405d900e04bc2ce826509a5010618183d0803f1764451401185ee0712007c02b04d6080c008852d0082003c00f843d04f6400c01688b500ba3334135827b005a00ac38b8d3b198e200a02ec6910962141c231852d1ffa14c42398eb10e360b3c08b8da50dba1bdc1f884750aa204441ab86ad06ca071c3a68f1c803f080c020802b00ae0044007826b00ba1494037880302d6007c0f6891680df0bfc28384630a5a16c47f8858f096214c4239871b0e2e3ac41f183ef07da0a546d286d70dba34ec1ab84750aa23ed4088835906ce3824092806f05da0bd419586cd06521dec3bf82250f0901be27a8413038e0e643a686cc80bb015c283802d06c60bc41b784910dba0c2c76784b110cd003e020801100ba003c037802c801f09ac00880410406017401580570a4a384c296893f1fe21c6c38b868d1a76003c0f6891280df00ac10180570a5a09ac1b182f106de061c49f86330ca901761018041002214b4135802b04f6384c016893f0b62183438b8d3b198e1ff2020c20304d601042c885b1029a07e412a40418082384c10180110a5a00ac0b287910391010610182710b8e04b446a401180560174345805700220174292826b040600ac51b85f903da05ac0378915025e0102037c5b107d2084a034cffb086d0046101802b00ba0bfc34581a5146e17e440087390e6e16c41f4838b0b220e44008821280bb09ac7848203005601a470990030322356403782a500ba28dc2fc88010fa616c40428391040e38ea02ec0691ab20a94801806f1c2609ac7848191146e0244447889d109223341c882f1025e01747d2409190ca22cc49e8261030230b2034c5a904d6)))) (q (q (ReplayFast.packedGroup 6 0x962040c07b04a101fe68381e280f7001c784819b04b2194c7af80bb0566014a03cccf71c5a035c12b4075889e32e2016c38f0059010e0ff802f049e093402181091e7e01c2021c24f0212010a039c07d002901c60728460809f397c00bc0170fb216f400b87d9001e013c3eb406380061172027ce530f91005e00b87d31ad21f5c284804f0f8e1d043e4404f8a8a005c3e9860b1e06018a00bc4d90f9601c43e3804f002e1f146b48dcb0fae38440b240178a3e005a038c4d90f96372c0b28071009e1f42038c72b094a12a480487ce80c705943ec8063095a01c2031c7d900c601c63b287d080c71f640b282030fae1634284852b0e421c8c67585cd1ce2193403187cb0366097c09687b119221bb440e81eb07ca0f8c1f381e90e0e366c3258cd280c739c412f8d211f9d014607c83d68097114404d4049849209a4013403d8892092a01cc66b052d00a615284208027114c009402784fa09fc003c007024200a47524019894608c2003c03d04ee09e40138e5f063600646348847175a08c40ec817704b22c7461a8f5d156600e47c880a5000d009e013827904ee0c6c5d48235189607640b08b12804f00f413b822f004e083c18d8e5f1e120964738870b1eba06ac5cf81d114f900f601e8029018e1cea023c46d166500f65bb8b3304f211b201ccab3028a2dda015c2a512d500a6014827719fd00a60078027018e07bc0b780290eb206fc13b82791e12095412c8e710e160c442c0858701de3d747ea83d70072197416c82a5023d00a60f7816f01d209dc0638279004e3c2412a82591ce21c2c188857b0b023d747ea8291005200e416c82a5005500e614b80390f621efc1389000807309c47c8402b98ea1bfc37381648053031c037844f05c631c46208cb7176a2e1c5638777041a0744023402784ee0022010c09305d601ec2f6401d8b9200342f440098012006401e8c0e8033002400c8b17015602940548c831552315c64584511912025c2ac804880330ca40048aa90162320c645834308a2341405f400980122eac00c8b1702c231ea00ccc8b005610f40138c8500320b0c169832d190500660158027009632040288c830d1e0dd405d8bdd003a0cc41948aa900c601fc031802b004e32140398b6d00122eac00c80cf020e00a401c813900ea27dc040828700f1007605d8027190a00245d5807316da3fac759801d00e22aa4372802100fe020400cc19d0032049c029408180523ddc7a8407f80122eac0398b6d020e00a401c82e5191a08ac62b827903b20be463d4051804e32140048bab087a01cc1a18eb3065a2aa417082e91fb60142025c02b004e00245d5807f181e1a3c7b9804a80ff00ac21e80bb1b3a14847928aa917ba01fc16d832c80ff320c644806305ce048c1908f3a80c7009c0048bab00e62db40838c7f1fb60c14043402b8056002403f80630e9501fe6448c8b0896020a015cc890056085c02c402b8102009e0138c0f00122eac0ab8c7a804f009c015406380e60ca4136402b80122eac0158c0f029e2f743a5806306523224210807f19d2107c34e82a10bfa3cc408c8fcd1c4100ae434802b0cd9020e03f84211cbe168404d406380c6410c60740638106018c5ee4083a086322c7b980090e9501ce03981211cbe03da039c0731cbe20b203fc5a7084101ce5ee8c0f00c700240a78baa8097053c5ee403d815a024455440098012322a013c455191100260138b17001231ec0af831117b9009e00480bb0e623222010cc7f1fb618f2004c0091dca00246a78c0f004210f408e868f19122f740a88b1700fe0a12010c11d004e020200ccc65035201ca004cc0f00c6009c1d883c5079a0f3c6428c81022a00f416480d316da00a400c8c65012a2aa4010836b18ae32240048083009611f2041c0a31fb501ce0478c2e80132db464282c905fe00247ed831906420c5464182af027e2c5a004c11500120fc2010cc85059200f46078115087a1a3c644802100fe029c58b82ff063201cc63f8fdb0c6e19dc0414021981e3214644868f18ca2db408a814b004206b43c681cd1ee6190c7ed8eb717b9029e6328b6d0052321420380cb191a3fa40d8863104721af47ed82a906b611bc2a584b8812b006406983c5079a320460783cf004e02543478b2719122c5c7b7815117b902565b68c8505920ec464480951fb60c8c051c38101ca015a04acf27019a03444ac8bdc80330f1460780950d1e38dc5ee81511c6a2c5c00c8f52812b009c1e280819912039402c4063816a02b40538c8315522c9c58b402781a604dc302814080432c5c6078c65029605443a58c8b17ba036c07f8c85004e2c5c01081ad181e044c0598d790db601ac0318c810592020432f855f087a1a3c2a580e080a3042c1d98c7f191a0b2c0138039012a315c057829d044619cc338867d0786122c2578c4d01460142057c039191a31fc1d9810b012a315c1ee82cb004e02bc33e86a707e63fa42598629015a09e460740af812a315c16580270786122c25484ab189a08e4051c1d9014a2c5a04ac2cb004e02bc0d7862b0c5208e433a867d053a12a41e14091816a029c6448c831e2a2c5a047cc65034606c462683451919021e1fb8eb681070a24162829a810300f4164836a80df1154820402399ea39f424b80ed00460d2415e406980ae00ac034842117c901a6037805900d2) (ReplayFast.packedGroup 6 0x1a0c0884067815202b409d40039f3a030c2e4800300ce04640108071010e1eac12e857b01b900860b78007010205c42f680ef004209748118f9e8233018c10e8f5f0622025a061c119018614b42de81690c1a1c5c6ad8cd1009d046605a80c3107a1f0c72f801719a21c343658f7f094a0464757814382ca1fda061c0b5018602dc0b68271018e020c2768cb9002e050c49140c3818602da0b6c0b702da030e0688ffd0e3219a438d86dd0186173c29680e51cbe005c76581fb032a09c411b416d87f602dc033805d1afe1c5c35280c680cf072c21480670126018a0b4ce530f69059605a80e50e82201a0adc25d0d86002a086c2a5010e079c07d846103ce000c14740fb8e9203ea01fc03f0505021e7b98451054a021a076c0e502b603b2059c451054a02cc7b982a501a6114434a4109851617d2076c039001101b6036802681bf0a9403140538212041c029406380c605745fe80ed192d018e086806301a6220a031c329001e0594009874701be003c009806282cb037c194800f060e073c00140df8fe2220a000c00101bd0586421838910ed057e21a84ba82bb0c441a5415999ee3f541414153866a01f40628027000e054a0abc1290189054e056815482a30554194833f1ae9017e02f80cb0dea20520a7c519034105363b38afb1729051e75d80fa828b0cb419b8f52827f01ec013413d886e00ac21d413b98422edc0ab8c948117129407d4061825204ac03090231e1d010e021808a8273347c045406180c2022a09bc313011504d62ca808a8267276c045402f805e022a097c2b1011504ae6b1808a825307cc04541278306022a092c253011503a62a580e88247212c04541218a963db2070c54b01c1019e2a58066823b07fc045411b89d2022a08cc54b1cc5045e0cb808a822b1c1404541139ff6022a06fc54b01bd04462a58cc48217236c0454109898a022a083c4c30115041629e808a820714ec04541018a36022a07fc54b09c1029e2a580a681f7159c045408f8382023a037c00300dd008e16f802281e30a940b640b181e202da045c0b501f616f413880b11cfe022a07dc94d016302d40588e87011502f66848d7e8163022c41c84931121022e04580b50161022e0458e5f0179022e745808a81f3303458a815918f103de07d80ca81eb097c40a8e930fd9036e0da80db0b020ed436d8e4a8153009c00c828280d73b944b840339eaa009a014c5670bda1baa00ec57b050603bc00e806e803303d4019800f04e6001c13480f700321eac12e811d03b2080407780fd015201ac1964019865207647b980a901f200a444f801881f3016400c811d079605b466740a9888a02a441e8017048a006408e822681ef020c04340f5801e09c40148c94806700cc67540f380de0624006886881db05745dc4097992e2cb40b08bb880db0204036806e80ff027c04b406d84ea04a4752806d00ca02ec0ef8f0900fd01b6076812901e601b4126841081e70b5438a40ed825205cc1248f3081d7092403d409d83e202741b040e780fa3542067c7bf1cb61eda062c02701020a02061c0d1018a12b4061852d1cbe005c122821a8187164c027405f9022033c02f85f9016a075c4b3405f819e017c133887280bf017c21789db0142033c09784d31cbe1a6202fc43d00be039c38b80ed01d5017e02f80c30c3903b672f80cf02ca099440840eb9ab634ec68c80ce81cf35fc4b340b580be33aa059cfa11fa502b671b8fd11c69021e610900b192901d6095808680bf191c01981470b96151c056403380be172c2e285cd010600cc0598d4f05423e7403a8f0d0486324a03ac22d033601b420782bf00e902ce31f8033810616042e285cd0166095c22280328167020c02f85cd1a9e401a019c3d9006632ca02fc5cb0b02151c12e805f028e02b600d80ad03361e5a056c06503de3eea02fc58104aa017c2e2861b015311140d2405f8152172c2e285cd0b0202b4059887310de21c42c68509095a095472f825f1086017c2fa40b38166171421e8581063e0952059c5c50b9a20442e585cd101a02a4056858d0b9a160412a8e5f04be389400b880f0e1a09147f240ad8b0210f42e585c50b9a354c72f809b04ba212c0f98f73002e204440687b7092a0914369880a815310f42e285cd019e02a472f80ad0b26039c05a80b31aa6026c06540b58b96173405a85c5019e16bc256852b0a1a0c5a03acbb5194e32c2037c06f02e20612037c06f00ea410203bc32500ee3d6a007c00f1f0500e6007803881d3003c1bd40e7801e1b1a072c00f0599038600782a281af003c39f40d1801e20ea067c00f12c9033600787c08197003c40940c7801e2012062c00f1061030600787ea817f003c3a140bd801e237205bc00f107d02d6007895c8167003c4b040b1801e2642057c00f112902b600788be8157003c42640a9801e21d2053c00f0a4d029600788288117003c4a54029801e00a2015c00f0852022c01580a506223d7c30c40a5814a227c7e986cf02a9029675983da805b3f9c01640a3893e21ec0cc82b8812f0a4c012409586f2308a049c3110cae0872048ccb9087a020e0078420810309d40b88cff04ea001c09382590106023c040408787720d1a016c325005901ee093808704ea01ea043c27504b101ee003808f04a2021c03d81de811f01940db4087800e02ec04080839f3e)) (q (ReplayFast.packedGroup 6 0x7412e400b81520d4c75d87728013018c001903506ba034c0a2800a800300040038e5f001202b400980a9001a000c007802b00c5002600080071cbe0024001800d001e018c005802b0061003e00180071ee2003c059837e801f001c01c400d800e0a9401f40098002001c72f8005803202a412c80031ee201e40a040019cbe0014004815d00023f5419d88ce8003008c0048e5f00f600140ae80f30002003400e825d1ce6003c7af8016801f008c12f800901e6397c001807b000a0574000800d0bda129414a800f016a12dc739854903c200441388047091e250a008c4bd1f3a066a006ce5f000601ec6828e730136025c0318f5f0a92003400d801102420a3200dc0ff01c20b1c014400d8006397c04d8063026e0a8409340019cbe000c00280010136024402b4001804600240798e5f00f6057400e8f6104ba003400080f11ee61862000c0230012397c03d801d04ba03247cf80f30bda0014682815d016a17bc67a801b1ebe0cf40ee812500020b5a00dc00902ba025a006c023001203cc002800d010602443aa803a801b008c0048e5f00f6007412e8f5d01e63d84078802c8013001400480b5086e008c0028009016a10d40018e5f01363e74006802e8027353c3f84009800a02a40568094800b004c00d8063000a081401e40058036004c031800501ce0252002c01b0026018c0048003000a034c379401b800600ac009806b000a00d401840138312004c7ce8021003d004e01180b51cbe02040b8818902de05740b3800304be003c031812d00363e7c15080210516025c7af807d03ba00940718cb9002600a48118e7d032601040838e1f103a047c38880a10c92052404481608047397c09f8280802b397c04d8002801f008c00a800f000600ac01fc03900c500f672f821d0506023c38a403981260252011c015001e008c0188d4f012a00d61528151000500c605a806300060ca4152843b0e8e0d0c11080708047003c0ad8015001e353c25d82a50d29005600780b5005e008c00a8d4f02bd008e00a800f005e01f401180b5086a000c09880d501061bca011c00f005e37bc03281f10172005e7ce873c802b000c007802f016a397c01182a1002e098400a803500320024018403584aa01cc07c40319cbe003c0178015010620b43794015816a397c011801704c2003c01782a11f3a026c09e8549001a09540f68201002a13ec6ba859b029a079406980db01fa1b6c022803d06a100362a485c9003200341b0859b01ce0d24028402f816a018c43e825904ba000c222813d086a00642bd85810b0e08042a4836100aa071403f800d03c20ca404f83490bba0364051810b01d21d1a011c2710109005e13880ae801f397c03d8f9d02ba001c01380f3002e17b40108f61003a39cc12e873d01763e7c0b980230dc608fc0074017802e007e72f800300f6009c7ce8007016a1114025813d054a05bc0b8854906c2076c0f080fb08ee408c0c98077097e029c02940179cbe01ec0ae88888013000c1948605000b02d41b0813d029d000e00280b5016e000c00b80d1001200bc06585bb072e00c46f9801f00ba046c052401f800a005c0688003001204cc06080b5016e00bc06583971bfe1aec38e85bb01ae02fc30784ef00b6031a004c005016a02dc004843500c603dc6a78271175900260048005016a16f405b4009800a005c0688003001201740858f9d00c1002600280b5001202da00bc01f000a02d405b805d0b6200c4783871b1b4a0bcc00280b5016e033400181291cbe048c09b80170132040416080a506b2022c6e94031800a02d413880b6803f001405a80b704e2000c0818005019a007c09680630062020c01a8123007204040ed40398252397c3328778806b000c19481228063001405a80b70b62184400280030226030400f812d00c610a406583971c621c5a00fc005016a02dc2e380c680130e2c063400580120014305801f086a003a004c00300720474018803504be002201cc03504d2000c094812f020a04dc09181e102020ca41418665008600c467c814b1c9a04343d540358006055a004c517000a0024134828b1f1100c600f80cf0009007e00280030252007c02c802f1cbe04dc062828b0a0a097c7c4401f9cbe005c00f85bd0009007e2cc843d000a182c0018e8d025a018c21b82590226097c0c68f88800b02d4001801f1066001441e8129022a20ac3e18e5f002e00e4058870d0cc600d200fc7c3003e20ac00284891f7a1944027401f9cbe02c43838d33000604042448129022e0bb409586d11a6a0972002c003009204d40024003809a00c4001801f016a00fa026c003016a00c440a803f886a018c6a78d608063000c02f804d1f3a019c01f803100e900fe3f887aa8063152404e80e700620784141803f05663c32033c06f004100c600381ef012a0d0c018405f80be09640a9825480bf097c026800301ca397c00b80b500be02dc41e87c30b320b4407a80111055017e00180b5021e397c02f8016809b000c05a804d021e039472f801700ce097c043805f8a5a183402f87190e2e19a46ad810901a209c40b14087816a050c05b40679cbe000c05a804d021e031401381e7000e070407683590e2a01c2026c003016a01340378f9d0041013603a81bd08760252001c0c3016a000c0418cb9086e02740338d0502e6410439d8f55009a) (q (ReplayFast.packedGroup 3 0x2ac42780bd1081000e0028009011a0554004800504b6056419480030002348a002ce5f00160012006c00b001200340038019004e38dc00a8094801b0034007401181e601b2006c0090016003418880bb002a025a007c00b00120034019800b000209a4001809b192d0036000825b01520a0460b8ea3045237bc68b80028017002c0008c9480170a940008c968013002406f800a80130024005c96b00050026001894900c6026c0058129001a25240058129000201a40048139028e0d4a005c00b00320962005c0031292018c04d80010016002403d8037034d002e001800100d205ac4a480630136002c006c07b004e) (ReplayFast.packedGroup 1 0x3e74004800d000603ac0058007000202d40088e5f004e05642f6825f1eba062c04185290ef2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19954 : (runProg 6 (evenMask 217) (s19954,get4 s19954 0) p19954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h45 h46 h47 h64 h78 h79 h86 h87 h91 h93 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u95 := (R u96 (R u93 (R u87 Z1581 87) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have u85 := (R u117 (R u93 (R u87 Z1064 87) 93) 117)
  have good : Claims4 f s19954 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4864 u78 78) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6286,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2278,(R (R Z7410 u64 64) u128 128),Z2278,Z2278⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R Z225 u85 85),(R Z5177 u86 86),(R Z225 u85 85),(R Z225 u85 85)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6773,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2608,(R (R Z7753 u64 64) u128 128),Z2608,Z2608⟩,Z3651⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5677,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1928,Z6940,Z1928,Z1928⟩,(R u117 Z2747 117),Z3861⟩,⟨⟨Z882,Z5862,Z882,Z882⟩,⟨Z2072,(R Z7159 u46 46),Z2072,Z2072⟩,(R u121 Z2938 121),(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4888 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1328,Z6422,Z1328,Z1328⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3331⟩,⟨⟨(R Z329 u79 79),Z5361,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1760 u106 106),(R (R Z6838 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2663,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2663,Z2663⟩,Z3719⟩,⟨⟨(R u68 Z583 68),Z5748,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1967,Z7016,Z1967,Z1967⟩,(R u117 Z2784 117),(R Z3985 u78 78)⟩,⟨⟨(R u4 Z976 4),Z5978,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2138,(R Z7223 u46 46),Z2138,Z2138⟩,(R u121 Z2973 121),Z4686⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5078 u86 86) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z1396 27),(R (R Z6565 u64 64) u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7561 u46 46) u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3413⟩,⟨⟨(R u68 Z371 68),Z5389,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1817,(R (R Z6873 u64 64) u128 128),Z1817,Z1817⟩,Z2697,Z3759⟩,⟨⟨Z664,(R Z5777 u106 106),Z664,Z664⟩,⟨Z2011,(R Z7073 u95 95),Z2011,Z2011⟩,(R u117 Z2844 117),(R Z4042 u78 78)⟩,⟨⟨(R u68 Z1013 68),Z6078,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2220,Z7302,Z2220,Z2220⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4766 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5150 u86 86) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1517,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1517,Z1517⟩,⟨(R Z2506 u128 128),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3563⟩,⟨⟨(R u65 Z430 65),Z5415,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u68 Z1857 68),Z6907,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2718,Z3806⟩,⟨⟨(R u15 Z722 15),Z5812,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2040,(R Z7124 u46 46),Z2040,Z2040⟩,(R Z2906 u128 128),Z4294⟩,⟨⟨(R (R u87 (R Z1177 u85 85) 87) u95 95),Z6162,(R (R u87 (R Z1177 u85 85) 87) u95 95),(R (R u87 (R Z1177 u85 85) 87) u95 95)⟩,⟨Z2245,(R Z7364 u95 95),Z2245,Z2245⟩,Z3094,(R Z4842 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4869 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1294,Z6326,Z1294,Z1294⟩,⟨(R Z2290 u106 106),(R Z7444 u95 95),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3209 u125 125)⟩,⟨⟨Z248,(R Z5181 u86 86),Z248,Z248⟩,⟨(R u1 Z1663 1),(R Z6789 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2613,Z2613⟩,Z3677⟩,⟨⟨(R u4 Z554 4),Z5697,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1946 u46 46),(R (R Z6945 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2755 53),Z3874⟩,⟨⟨Z890,Z5867,Z890,Z890⟩,⟨Z2078,(R Z7168 u46 46),Z2078,Z2078⟩,(R (R u121 Z2945 121) u125 125),(R Z4578 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4892 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1339,Z6450,Z1339,Z1339⟩,⟨Z2432,Z7517,Z2432,Z2432⟩,Z3351⟩,⟨⟨(R u4 Z340 4),Z5372,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1764 u106 106),(R (R Z6847 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2668,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2668,Z2668⟩,Z3726⟩,⟨⟨(R u68 Z590 68),(R Z5755 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1972,(R (R Z7031 u46 46) u47 47),Z1972,Z1972⟩,Z2806,(R Z4008 u78 78)⟩,⟨⟨(R u4 Z984 4),Z6002,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2158 u46 46),(R (R Z7247 u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u121 Z2979 121),Z4722⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5084 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1433 96),Z6634,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2482,(R Z7584 u46 46),Z2482,Z2482⟩,Z3456⟩,⟨⟨(R u68 Z378 68),Z5401,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2701,Z3776⟩,⟨⟨(R Z676 u46 46),(R Z5783 u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z2021,Z7085,Z2021,Z2021⟩,(R u117 (R u87 Z2848 87) 117),(R Z4142 u86 86)⟩,⟨⟨Z1082,Z6106,Z1082,Z1082⟩,⟨Z2224,(R Z7334 u95 95),Z2224,Z2224⟩,(R u121 Z3028 121),(R (R Z4789 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5155 u86 86) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6727 u46 46),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3575⟩,⟨⟨Z459,Z5654,Z459,Z459⟩,⟨(R u68 Z1863 68),(R (R Z6916 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2725 53),Z3828⟩,⟨⟨(R u15 Z759 15),Z5816,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2052,(R Z7133 u46 46),Z2052,Z2052⟩,(R Z2911 u128 128),Z4303⟩,⟨⟨Z1195,Z6174,Z1195,Z1195⟩,⟨Z2254,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2254,Z2254⟩,(R Z3101 u128 128),(R Z4846 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4873 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1302,Z6350,Z1302,Z1302⟩,⟨(R Z2294 u106 106),(R Z7456 u95 95),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z5189 u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u65 Z1698 65),(R Z6802 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,(R (R (R Z7790 u64 64) u95 95) u128 128),Z2639,Z2639⟩,Z3690⟩,⟨⟨(R u4 Z561 4),(R Z5710 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1951,(R (R Z6981 u64 64) u128 128),Z1951,Z1951⟩,(R u53 Z2759 53),Z3878⟩,⟨⟨(R Z915 u86 86),Z5871,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z7184 u46 46),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R u57 Z2949 57),(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4896 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u27 Z1349 27),Z6506,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2448 u109 109),(R (R Z7535 u46 46) u95 95),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3357⟩,⟨⟨(R u4 Z347 4),(R Z5377 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1789,(R (R Z6853 u47 47) u95 95),Z1789,Z1789⟩,⟨Z2677,(R (R Z7843 u46 46) u47 47),Z2677,Z2677⟩,Z3732⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z5768 u106 106),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1977,(R Z7044 u95 95),Z1977,Z1977⟩,(R u53 Z2817 53),(R Z4026 u78 78)⟩,⟨⟨(R u4 Z990 4),(R Z6018 u47 47),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2189,(R (R Z7282 u64 64) u128 128),Z2189,Z2189⟩,(R u57 Z3000 57),(R (R Z4752 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5128 u86 86) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1444 u91 91),(R Z6658 u46 46),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2489,(R (R Z7627 u46 46) u47 47),Z2489,Z2489⟩,Z3471⟩,⟨⟨(R u1 Z392 1),Z5406,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u4 Z1834 4),Z6886,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2707,Z3784⟩,⟨⟨(R u15 Z707 15),(R Z5787 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z2026,(R Z7092 u47 47),Z2026,Z2026⟩,(R Z2880 u64 64),(R Z4178 u86 86)⟩,⟨⟨Z1093,Z6129,Z1093,Z1093⟩,⟨Z2236,(R (R Z7342 u64 64) u128 128),Z2236,Z2236⟩,Z3052,(R Z4794 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z5161 u86 86),Z175,Z175⟩,⟨(R u27 (R u15 Z1572 15) 27),Z6740,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨Z2576,(R (R Z7727 u46 46) u47 47),Z2576,Z2576⟩,Z3613⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5666 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6927,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u53 Z2731 53),Z3835⟩,⟨⟨(R u96 Z804 96),Z5847,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2059,(R Z7140 u95 95),Z2059,Z2059⟩,(R u57 Z2928 57),Z4490⟩,⟨⟨(R u96 (R u87 Z1216 87) 96),(R (R Z6230 u64 64) u128 128),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2264,(R Z7384 u46 46),Z2264,Z2264⟩,Z3158,(R Z4855 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4884 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1313,Z6382,Z1313,Z1313⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z7467 u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨Z281,Z5354,Z281,Z281⟩,⟨Z1729,(R Z6820 u95 95),Z1729,Z1729⟩,⟨Z2658,(R (R (R Z7796 u64 64) u95 95) u128 128),Z2658,Z2658⟩,Z3712⟩,⟨⟨(R u68 Z574 68),(R Z5715 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1961,(R Z7004 u95 95),Z1961,Z1961⟩,(R u53 Z2763 53),Z3883⟩,⟨⟨(R u87 Z956 87),Z5962,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z7198 u46 46),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,(R u57 Z2953 57),Z4671⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4900 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u27 Z1364 27),(R Z6522 u47 47),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2452 u79 79),(R (R Z7545 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3376⟩,⟨⟨(R u68 Z361 68),(R Z5381 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1805,(R (R Z6862 u64 64) u128 128),Z1805,Z1805⟩,⟨Z2692,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z2692,Z2692⟩,Z3738⟩,⟨⟨Z657,(R Z5772 u106 106),Z657,Z657⟩,⟨(R Z2003 u47 47),(R Z7059 u95 95),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u117 Z2834 117),(R Z4035 u78 78)⟩,⟨⟨(R u68 Z1006 68),Z6034,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2215 u47 47),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z3010 57),(R (R Z4761 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5137 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R (R u93 (R Z1497 u85 85) 93) u95 95) u125 125),(R Z6678 u47 47),(R (R (R u93 (R Z1497 u85 85) 93) u95 95) u125 125),(R (R (R u93 (R Z1497 u85 85) 93) u95 95) u125 125)⟩,⟨Z2498,(R (R Z7656 u46 46) u95 95),Z2498,Z2498⟩,Z3530⟩,⟨⟨(R u65 Z422 65),Z5410,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u68 Z1848 68),(R Z6897 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2714,Z3791⟩,⟨⟨(R u15 Z713 15),Z5807,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z2030,Z7118,Z2030,Z2030⟩,Z2895,Z4266⟩,⟨⟨(R u87 Z1161 87),Z6150,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2240,(R Z7353 u95 95),Z2240,Z2240⟩,(R Z3075 u64 64),(R Z4798 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5172 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1649 96),(R Z6755 u95 95),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2598,(R (R Z7738 u47 47) u95 95),Z2598,Z2598⟩,Z3637⟩,⟨⟨Z493,(R Z5670 u106 106),Z493,Z493⟩,⟨(R u117 Z1907 117),Z6934,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2738 117),Z3854⟩,⟨⟨(R u65 Z845 65),Z5852,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2065,(R Z7148 u46 46),Z2065,Z2065⟩,(R u121 Z2933 121),Z4510⟩,⟨⟨Z1235,Z6266,Z1235,Z1235⟩,⟨Z2273,(R (R Z7392 u46 46) u47 47),Z2273,Z2273⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z4859 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4865 u78 78) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1288,(R (R Z6290 u64 64) u128 128),Z1288,Z1288⟩,⟨Z2285,Z7428,Z2285,Z2285⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z228,(R Z5178 u86 86),Z228,Z228⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z6775 u46 46),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2609,(R (R Z7758 u64 64) u128 128),Z2609,Z2609⟩,Z3671⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5678,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1931,Z6941,Z1931,Z1931⟩,(R (R u117 (R Z2752 u85 85) 117) u125 125),Z3866⟩,⟨⟨Z885,Z5864,Z885,Z885⟩,⟨Z2073,(R Z7163 u46 46),Z2073,Z2073⟩,(R u121 Z2942 121),(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4889 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1329,Z6426,Z1329,Z1329⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3333⟩,⟨⟨Z334,Z5362,Z334,Z334⟩,⟨Z1761,(R Z6839 u95 95),Z1761,Z1761⟩,⟨Z2665,(R (R (R Z7816 u47 47) u64 64) u128 128),Z2665,Z2665⟩,Z3721⟩,⟨⟨(R u68 Z586 68),Z5749,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1968,(R (R Z7021 u64 64) u128 128),Z1968,Z1968⟩,(R u117 Z2785 117),(R Z3987 u78 78)⟩,⟨⟨(R u4 Z978 4),Z5986,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2140,(R (R Z7226 u64 64) u128 128),Z2140,Z2140⟩,(R u121 Z2974 121),Z4690⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5079 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1397 27),(R (R Z6566 u64 64) u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3417⟩,⟨⟨(R u68 Z372 68),Z5397,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1818,(R Z6874 u46 46),Z1818,Z1818⟩,Z2698,Z3762⟩,⟨⟨Z666,(R Z5778 u106 106),Z666,Z666⟩,⟨Z2012,(R Z7078 u46 46),Z2012,Z2012⟩,(R u117 (R u87 Z2845 87) 117),(R Z4043 u78 78)⟩,⟨⟨(R u68 Z1015 68),Z6082,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2221,(R Z7303 u46 46),Z2221,Z2221⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4767 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5151 u86 86) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1518,(R (R Z6710 u64 64) u128 128),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7689,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3566⟩,⟨⟨(R u65 Z431 65),Z5416,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u68 Z1859 68),(R Z6908 u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2721 53),Z3823⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5813,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z2044,(R Z7125 u47 47),Z2044,Z2044⟩,(R Z2907 u128 128),Z4298⟩,⟨⟨(R (R u87 (R Z1179 u85 85) 87) u95 95),(R (R Z6165 u64 64) u128 128),(R (R u87 (R Z1179 u85 85) 87) u95 95),(R (R u87 (R Z1179 u85 85) 87) u95 95)⟩,⟨Z2248,(R Z7365 u95 95),Z2248,Z2248⟩,Z3098,(R Z4843 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4870 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1296,(R Z6334 u46 46),Z1296,Z1296⟩,⟨(R Z2291 u106 106),(R Z7449 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3211⟩,⟨⟨Z249,(R Z5182 u86 86),Z249,Z249⟩,⟨(R u65 Z1689 65),(R (R Z6792 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R (R (R Z7767 u47 47) u64 64) u128 128),Z2623,Z2623⟩,Z3683⟩,⟨⟨(R u4 Z555 4),Z5704,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1948 u46 46),(R (R Z6958 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2756 53),Z3875⟩,⟨⟨(R Z911 u86 86),Z5868,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2080,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2080,Z2080⟩,Z2946,(R Z4579 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4893 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1340,(R (R Z6490 u64 64) u128 128),Z1340,Z1340⟩,⟨Z2433,Z7526,Z2433,Z2433⟩,Z3352⟩,⟨⟨(R u4 Z341 4),(R Z5373 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1765,(R Z6850 u95 95),Z1765,Z1765⟩,⟨Z2670,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2670,Z2670⟩,Z3727⟩,⟨⟨(R u68 Z592 68),(R Z5757 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1973,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1973,Z1973⟩,(R u53 Z2807 53),(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R u4 Z986 4),Z6006,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2159 u46 46),(R (R Z7256 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2981 121),Z4726⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5085 u86 86),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1435,Z6646,Z1435,Z1435⟩,⟨Z2484,(R (R Z7587 u64 64) u128 128),Z2484,Z2484⟩,Z3460⟩,⟨⟨(R u68 Z379 68),Z5402,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2703,Z3778⟩,⟨⟨(R Z677 u46 46),(R Z5784 u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z2023,Z7087,Z2023,Z2023⟩,Z2859,(R (R Z4150 u86 86) u106 106)⟩,⟨⟨Z1084,Z6110,Z1084,Z1084⟩,⟨Z2228,Z7336,Z2228,Z2228⟩,(R u121 Z3036 121),(R Z4790 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5156 u86 86) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z6730 u64 64) u128 128),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7712,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3582⟩,⟨⟨Z461,Z5659,Z461,Z461⟩,⟨(R u68 Z1864 68),Z6920,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2726 53),Z3829⟩,⟨⟨(R u15 Z762 15),Z5839,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2053,(R Z7134 u47 47),Z2053,Z2053⟩,(R u57 Z2914 57),Z4304⟩,⟨⟨Z1198,Z6206,Z1198,Z1198⟩,⟨Z2255,(R Z7373 u46 46),Z2255,Z2255⟩,Z3102,(R Z4847 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4874 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1305,Z6354,Z1305,Z1305⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R Z7457 u46 46) u95 95),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R Z277 u86 86),(R Z5191 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1706,(R Z6803 u47 47),Z1706,Z1706⟩,⟨Z2646,(R (R (R Z7791 u46 46) u47 47) u95 95),Z2646,Z2646⟩,Z3691⟩,⟨⟨(R u4 Z563 4),(R Z5711 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1952,(R (R Z6991 u64 64) u128 128),Z1952,Z1952⟩,(R u53 Z2760 53),Z3880⟩,⟨⟨(R Z916 u86 86),Z5872,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u57 Z2091 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2950 57),(R Z4587 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4897 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u27 Z1352 27),Z6510,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z7536 u47 47) u95 95),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3359⟩,⟨⟨(R u4 Z351 4),(R Z5378 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1797,(R (R (R Z6855 u64 64) u95 95) u128 128),Z1797,Z1797⟩,⟨Z2681,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2681,Z2681⟩,Z3733⟩,⟨⟨Z653,(R Z5769 u106 106),Z653,Z653⟩,⟨Z1984,(R (R Z7052 u64 64) u128 128),Z1984,Z1984⟩,(R u53 Z2818 53),(R Z4028 u78 78)⟩,⟨⟨(R u68 Z999 68),Z6022,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2198,(R (R Z7286 u64 64) u128 128),Z2198,Z2198⟩,(R u57 Z3001 57),(R (R Z4756 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5129 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u93 Z1479 93),(R Z6662 u47 47),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2491,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2491,Z2491⟩,Z3489⟩,⟨⟨(R u65 Z415 65),Z5407,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1836 4),Z6889,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2709,Z3786⟩,⟨⟨(R u15 Z708 15),(R Z5788 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z2027,(R (R Z7094 u64 64) u128 128),Z2027,Z2027⟩,(R Z2881 u64 64),(R Z4182 u86 86)⟩,⟨⟨Z1097,Z6130,Z1097,Z1097⟩,⟨Z2237,Z7347,Z2237,Z2237⟩,Z3072,(R Z4795 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5162 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1643 96),(R Z6744 u46 46),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2581,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2581,Z2581⟩,Z3632⟩,⟨⟨(R Z490 u106 106),(R Z5667 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z6928 u46 46),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u53 Z2735 53),Z3837⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5849,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2060,(R (R Z7141 u46 46) u95 95),Z2060,Z2060⟩,(R (R u57 Z2929 57) u61 61),Z4502⟩,⟨⟨(R u96 (R u87 Z1217 87) 96),Z6234,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2266,(R (R Z7387 u64 64) u128 128),Z2266,Z2266⟩,(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z4856 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4885 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1319,Z6394,Z1319,Z1319⟩,⟨Z2388,(R (R Z7478 u64 64) u128 128),Z2388,Z2388⟩,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨(R Z304 u23 23),Z5356,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1734,(R Z6825 u46 46),Z1734,Z1734⟩,⟨Z2659,Z7797,Z2659,Z2659⟩,Z3713⟩,⟨⟨(R u68 Z577 68),(R Z5716 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1962,(R (R Z7006 u47 47) u95 95),Z1962,Z1962⟩,(R u117 Z2780 117),Z3884⟩,⟨⟨(R Z967 u91 91),Z5966,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2123 121),(R Z7199 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2954 57),Z4674⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4901 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u27 Z1365 27),Z6526,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2453 u79 79) u109 109),Z7546,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3378⟩,⟨⟨(R u68 Z365 68),Z5386,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1808,(R Z6865 u46 46),Z1808,Z1808⟩,⟨Z2693,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2693,Z2693⟩,Z3739⟩,⟨⟨Z658,(R Z5773 u106 106),Z658,Z658⟩,⟨Z2005,(R Z7064 u46 46),Z2005,Z2005⟩,(R u117 Z2835 117),(R Z4038 u78 78)⟩,⟨⟨(R u68 Z1008 68),Z6038,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2216,(R (R Z7292 u64 64) u128 128),Z2216,Z2216⟩,(R u57 Z3011 57),(R (R Z4762 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5142 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R u93 (R Z1498 u85 85) 93) u125 125),Z6682,(R (R u93 (R Z1498 u85 85) 93) u125 125),(R (R u93 (R Z1498 u85 85) 93) u125 125)⟩,⟨Z2502,(R (R (R Z7659 u64 64) u95 95) u128 128),Z2502,Z2502⟩,Z3531⟩,⟨⟨(R u65 Z424 65),Z5412,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1851 68),(R (R Z6900 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2715,Z3799⟩,⟨⟨(R u15 Z716 15),Z5808,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2032,(R Z7119 u95 95),Z2032,Z2032⟩,Z2897,(R Z4274 u106 106)⟩,⟨⟨(R u87 Z1165 87),(R Z6153 u46 46),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2241,(R Z7358 u46 46),Z2241,Z2241⟩,(R Z3077 u64 64),(R Z4838 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5174 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z6760 u46 46),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2602,(R (R (R Z7740 u64 64) u95 95) u128 128),Z2602,Z2602⟩,Z3641⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R Z5671 u106 106),(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨(R u117 Z1909 117),Z6936,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2740 117),Z3858⟩,⟨⟨(R u65 Z851 65),Z5859,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2066,(R (R Z7151 u64 64) u128 128),Z2066,Z2066⟩,(R u121 Z2934 121),(R Z4515 u106 106)⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),Z6270,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2274,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2274,Z2274⟩,(R (R Z3183 u46 46) u61 61),(R (R Z4861 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4866 u78 78) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1290,Z6302,Z1290,Z1290⟩,⟨Z2287,(R (R Z7433 u64 64) u128 128),Z2287,Z2287⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z237,(R Z5179 u86 86),Z237,Z237⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6778 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2610,(R (R Z7762 u64 64) u128 128),Z2610,Z2610⟩,Z3674⟩,⟨⟨Z546,Z5679,Z546,Z546⟩,⟨Z1937,(R Z6942 u46 46),Z1937,Z1937⟩,Z2753,Z3868⟩,⟨⟨Z888,Z5865,Z888,Z888⟩,⟨Z2076,(R (R Z7166 u64 64) u128 128),Z2076,Z2076⟩,(R u121 Z2943 121),(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4890 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1335,Z6442,Z1335,Z1335⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z7488 u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3337⟩,⟨⟨(R u4 Z335 4),Z5369,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1762 u106 106),(R Z6844 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2666,(R Z7823 u46 46),Z2666,Z2666⟩,Z3722⟩,⟨⟨(R u68 Z587 68),Z5751,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1970,(R (R Z7026 u64 64) u128 128),Z1970,Z1970⟩,(R u117 Z2787 117),(R Z4002 u78 78)⟩,⟨⟨(R u4 Z980 4),Z5990,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2151,(R (R Z7237 u64 64) u128 128),Z2151,Z2151⟩,(R u121 Z2976 121),Z4692⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5081 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z1398 27),(R (R Z6626 u64 64) u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z7565 u47 47) u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3418⟩,⟨⟨(R u68 Z373 68),Z5399,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1822 4),(R (R Z6877 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2699,Z3763⟩,⟨⟨Z669,(R Z5779 u106 106),Z669,Z669⟩,⟨Z2014,(R Z7079 u47 47),Z2014,Z2014⟩,(R u117 Z2846 117),(R Z4046 u78 78)⟩,⟨⟨(R u68 Z1016 68),Z6094,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2222,(R Z7304 u47 47),Z2222,Z2222⟩,(R u121 Z3026 121),(R Z4787 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5153 u86 86) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1519,Z6719,Z1519,Z1519⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7696 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3568⟩,⟨⟨Z440,Z5417,Z440,Z440⟩,⟨(R u68 Z1860 68),(R Z6913 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2722 53),Z3826⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5814,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z2046,(R (R Z7127 u64 64) u128 128),Z2046,Z2046⟩,(R Z2909 u128 128),Z4301⟩,⟨⟨(R (R u87 (R Z1181 u85 85) 87) u95 95),(R (R Z6166 u64 64) u128 128),(R (R u87 (R Z1181 u85 85) 87) u95 95),(R (R u87 (R Z1181 u85 85) 87) u95 95)⟩,⟨Z2250,(R (R Z7366 u46 46) u95 95),Z2250,Z2250⟩,(R Z3099 u128 128),(R Z4844 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4871 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1299,(R Z6338 u47 47),Z1299,Z1299⟩,⟨(R Z2292 u106 106),(R Z7450 u47 47),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z250,(R Z5184 u86 86),Z250,Z250⟩,⟨(R u65 Z1692 65),Z6796,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R (R Z7768 u64 64) u128 128),Z2634,Z2634⟩,Z3684⟩,⟨⟨(R u4 Z557 4),Z5706,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1949 u46 46),(R (R Z6970 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2757 53),Z3876⟩,⟨⟨(R Z913 u86 86),Z5869,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2081,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2081,Z2081⟩,(R u57 Z2947 57),(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4894 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u27 Z1346 27),Z6493,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2435,(R Z7528 u47 47),Z2435,Z2435⟩,Z3353⟩,⟨⟨(R u4 Z345 4),(R Z5375 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1782,(R Z6851 u95 95),Z1782,Z1782⟩,⟨Z2671,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2671,Z2671⟩,Z3729⟩,⟨⟨Z599,(R Z5759 u106 106),Z599,Z599⟩,⟨Z1974,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1974,Z1974⟩,(R u53 Z2808 53),(R (R Z4012 u78 78) u106 106)⟩,⟨⟨(R u4 Z987 4),Z6010,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2161 u46 46),(R (R (R Z7264 u64 64) u95 95) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z2998 u106 106),Z4730⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5086 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1438 96),(R (R Z6650 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2485,(R (R Z7596 u64 64) u128 128),Z2485,Z2485⟩,Z3465⟩,⟨⟨Z387,Z5404,Z387,Z387⟩,⟨(R u4 Z1831 4),(R (R Z6883 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2704,Z3780⟩,⟨⟨(R Z678 u46 46),(R Z5785 u106 106),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z2024,Z7090,Z2024,Z2024⟩,Z2871,(R (R Z4151 u86 86) u106 106)⟩,⟨⟨Z1088,Z6122,Z1088,Z1088⟩,⟨Z2233,Z7337,Z2233,Z2233⟩,(R u121 Z3037 121),(R Z4792 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5159 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u93 Z1533 93),Z6737,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7722 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3585⟩,⟨⟨Z462,(R Z5663 u106 106),Z462,Z462⟩,⟨Z1871,(R Z6923 u95 95),Z1871,Z1871⟩,(R u53 Z2728 53),Z3830⟩,⟨⟨(R Z784 u32 32),Z5842,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2056,(R (R Z7136 u64 64) u128 128),Z2056,Z2056⟩,(R u57 Z2917 57),Z4306⟩,⟨⟨(R (R Z1207 u23 23) u32 32),Z6210,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2259,Z7377,Z2259,Z2259⟩,(R Z3103 u128 128),(R Z4848 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4875 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1310,Z6358,Z1310,Z1310⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z7458 u47 47) u95 95),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z5192 u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1712,(R (R Z6805 u64 64) u128 128),Z1712,Z1712⟩,⟨Z2648,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z2648,Z2648⟩,Z3696⟩,⟨⟨(R u4 Z564 4),(R Z5713 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1955,(R Z6998 u47 47),Z1955,Z1955⟩,(R u53 Z2761 53),Z3881⟩,⟨⟨Z917,Z5954,Z917,Z917⟩,⟨(R u57 Z2093 57),Z7192,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2951 57),Z4599⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4898 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u27 Z1358 27),Z6514,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R (R Z7538 u64 64) u95 95) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3373⟩,⟨⟨(R u4 Z352 4),(R Z5379 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1802,(R Z6859 u46 46),Z1802,Z1802⟩,⟨Z2690,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2690,Z2690⟩,Z3735⟩,⟨⟨Z654,(R Z5770 u106 106),Z654,Z654⟩,⟨(R Z1998 u47 47),Z7053,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u53 Z2820 53),(R Z4032 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R (R Z6026 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2210 u47 47),(R (R Z7287 u46 46) u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3002 57),(R (R (R Z4758 u78 78) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5132 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R (R u93 (R Z1495 u85 85) 93) u95 95) u125 125),Z6666,(R (R (R u93 (R Z1495 u85 85) 93) u95 95) u125 125),(R (R (R u93 (R Z1495 u85 85) 93) u95 95) u125 125)⟩,⟨Z2493,(R (R Z7642 u64 64) u128 128),Z2493,Z2493⟩,Z3493⟩,⟨⟨(R u65 Z418 65),Z5408,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1837 4),Z6890,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2710,Z3787⟩,⟨⟨(R u15 Z710 15),Z5799,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2028,(R Z7109 u95 95),Z2028,Z2028⟩,(R Z2883 u64 64),(R Z4186 u86 86)⟩,⟨⟨Z1101,Z6142,Z1101,Z1101⟩,⟨Z2238,(R Z7349 u46 46),Z2238,Z2238⟩,(R Z3073 u64 64),(R Z4796 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5163 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1644 96),(R Z6745 u47 47),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2582,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2582,Z2582⟩,Z3633⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5668 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z6929 u47 47),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R (R u53 Z2736 53) u61 61),Z3839⟩,⟨⟨(R u1 Z814 1),Z5850,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2061,(R (R Z7142 u47 47) u95 95),Z2061,Z2061⟩,(R u121 Z2930 121),Z4506⟩,⟨⟨(R u96 Z1226 96),Z6250,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2267,(R Z7388 u46 46),Z2267,Z2267⟩,(R (R Z3180 u61 61) u64 64),(R Z4857 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4886 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1325,(R (R Z6397 u64 64) u128 128),Z1325,Z1325⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z7482 u64 64) u128 128),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R u87 Z317 87),Z5359,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1736,(R Z6830 u95 95),Z1736,Z1736⟩,⟨Z2660,(R Z7799 u46 46),Z2660,Z2660⟩,Z3716⟩,⟨⟨(R u68 Z580 68),Z5735,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1964,(R (R (R Z7008 u64 64) u95 95) u128 128),Z1964,Z1964⟩,(R u117 Z2781 117),Z3885⟩,⟨⟨Z970,Z5970,Z970,Z970⟩,⟨(R u121 Z2125 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2955 57),Z4682⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4902 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u27 Z1367 27),(R (R Z6530 u64 64) u128 128),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2454,(R Z7558 u47 47),Z2454,Z2454⟩,Z3380⟩,⟨⟨(R u68 Z366 68),Z5387,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1814,(R (R Z6868 u64 64) u128 128),Z1814,Z1814⟩,⟨Z2694,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2694,Z2694⟩,Z3756⟩,⟨⟨Z660,(R Z5775 u106 106),Z660,Z660⟩,⟨Z2007,(R (R Z7067 u64 64) u128 128),Z2007,Z2007⟩,(R u117 (R u87 Z2836 87) 117),(R Z4039 u78 78)⟩,⟨⟨(R u68 Z1010 68),Z6042,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2217,(R Z7298 u95 95),Z2217,Z2217⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4764 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5144 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R (R u93 (R Z1499 u85 85) 93) u95 95) u125 125),(R (R Z6686 u64 64) u128 128),(R (R (R u93 (R Z1499 u85 85) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u85 85) 93) u95 95) u125 125)⟩,⟨(R Z2503 u128 128),(R (R Z7681 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3548⟩,⟨⟨(R u65 Z427 65),Z5413,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u68 Z1853 68),Z6901,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2716,Z3800⟩,⟨⟨(R u15 Z717 15),Z5809,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2033,Z7120,Z2033,Z2033⟩,Z2901,Z4290⟩,⟨⟨(R u87 Z1174 87),(R Z6154 u46 46),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2242,(R (R Z7361 u64 64) u128 128),Z2242,Z2242⟩,Z3088,(R (R Z4839 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5175 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z6763 u64 64) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2606,Z7746,Z2606,Z2606⟩,Z3642⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5674,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u117 Z1913 117),(R Z6937 u95 95),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2742 117),Z3859⟩,⟨⟨Z864,Z5860,Z864,Z864⟩,⟨Z2070,Z7152,Z2070,Z2070⟩,(R u121 Z2936 121),Z4546⟩,⟨⟨(R u121 (R u93 Z1268 93) 121),Z6274,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2275,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2275,Z2275⟩,Z3201,(R (R Z4862 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4867 u78 78) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1293,Z6310,Z1293,Z1293⟩,⟨(R Z2289 u106 106),(R (R Z7443 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z243,(R Z5180 u86 86),Z243,Z243⟩,⟨Z1659,(R Z6784 u95 95),Z1659,Z1659⟩,⟨Z2611,(R (R Z7763 u46 46) u47 47),Z2611,Z2611⟩,Z3675⟩,⟨⟨(R u4 Z548 4),Z5692,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1945 u46 46),(R Z6943 u47 47),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2754 53),Z3873⟩,⟨⟨Z889,Z5866,Z889,Z889⟩,⟨Z2077,(R (R Z7167 u46 46) u47 47),Z2077,Z2077⟩,(R u121 Z2944 121),(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4891 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1336,(R (R Z6446 u64 64) u128 128),Z1336,Z1336⟩,⟨(R (R Z2400 u78 78) u106 106),Z7514,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3341⟩,⟨⟨(R u4 Z339 4),Z5370,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1763 u106 106),(R Z6845 u47 47),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2667,(R (R Z7827 u46 46) u47 47),Z2667,Z2667⟩,Z3725⟩,⟨⟨(R u68 Z589 68),Z5752,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1971,(R (R Z7030 u64 64) u128 128),Z1971,Z1971⟩,(R Z2805 u86 86),(R Z4004 u78 78)⟩,⟨⟨(R u4 Z982 4),(R Z5994 u95 95),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2157 u46 46),(R Z7244 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2977 121),Z4714⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5082 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1420 u32 32),Z6630,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2481,(R (R Z7566 u64 64) u128 128),Z2481,Z2481⟩,Z3451⟩,⟨⟨(R u68 Z377 68),Z5400,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u4 Z1825 4),(R (R Z6878 u46 46) u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2700,Z3775⟩,⟨⟨(R Z675 u46 46),(R Z5782 u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z2018,(R (R Z7081 u64 64) u128 128),Z2018,Z2018⟩,(R u117 (R u87 Z2847 87) 117),(R Z4126 u86 86)⟩,⟨⟨Z1077,(R (R Z6098 u64 64) u128 128),Z1077,Z1077⟩,⟨Z2223,(R (R Z7306 u64 64) u128 128),Z2223,Z2223⟩,(R u121 Z3027 121),(R Z4788 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5154 u86 86) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1520,Z6725,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7701 u46 46) u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3574⟩,⟨⟨Z453,(R Z5653 u106 106),Z453,Z453⟩,⟨(R u68 Z1862 68),(R Z6914 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2724 53),Z3827⟩,⟨⟨Z758,Z5815,Z758,Z758⟩,⟨Z2050,(R Z7128 u95 95),Z2050,Z2050⟩,(R Z2910 u128 128),Z4302⟩,⟨⟨Z1182,Z6170,Z1182,Z1182⟩,⟨Z2252,(R (R Z7367 u47 47) u95 95),Z2252,Z2252⟩,(R Z3100 u128 128),(R Z4845 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4872 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1300,(R (R Z6346 u64 64) u128 128),Z1300,Z1300⟩,⟨Z2293,(R (R Z7452 u64 64) u128 128),Z2293,Z2293⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z254,(R Z5187 u86 86),Z254,Z254⟩,⟨(R u65 Z1694 65),Z6798,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R (R (R Z7786 u64 64) u95 95) u128 128),Z2635,Z2635⟩,Z3686⟩,⟨⟨(R u4 Z560 4),Z5707,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1950 u46 46),Z6976,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2758 53),Z3877⟩,⟨⟨Z914,Z5870,Z914,Z914⟩,⟨Z2082,(R Z7179 u95 95),Z2082,Z2082⟩,(R u57 Z2948 57),(R Z4585 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4895 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u27 Z1347 27),Z6501,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2444,(R (R Z7530 u64 64) u128 128),Z2444,Z2444⟩,Z3355⟩,⟨⟨(R u4 Z346 4),(R Z5376 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1787,(R (R Z6852 u46 46) u95 95),Z1787,Z1787⟩,⟨Z2675,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2675,Z2675⟩,Z3730⟩,⟨⟨(R u45 (R u15 Z603 15) 45),(R Z5760 u106 106),(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,⟨Z1976,(R (R Z7036 u64 64) u128 128),Z1976,Z1976⟩,(R u53 Z2809 53),(R Z4016 u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z6014 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2162 u46 46),(R Z7274 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z2999,Z4731⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5087 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1439 96),Z6654,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2487,(R (R (R Z7604 u64 64) u95 95) u128 128),Z2487,Z2487⟩,Z3470⟩,⟨⟨(R u1 Z389 1),Z5405,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1833 4),Z6885,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2706,Z3782⟩,⟨⟨(R u15 Z706 15),(R Z5786 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2025,(R Z7091 u46 46),Z2025,Z2025⟩,Z2878,(R Z4166 u86 86)⟩,⟨⟨Z1090,Z6126,Z1090,Z1090⟩,⟨Z2234,(R Z7339 u46 46),Z2234,Z2234⟩,(R u121 Z3039 121),(R Z4793 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5160 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1539 96),(R Z6739 u95 95),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2560,(R (R Z7726 u64 64) u128 128),Z2560,Z2560⟩,Z3586⟩,⟨⟨(R Z487 u78 78),(R Z5665 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u53 Z1874 53),Z6924,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2729 53),Z3833⟩,⟨⟨(R u96 Z803 96),Z5844,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2058,(R Z7139 u95 95),Z2058,Z2058⟩,(R u57 Z2921 57),Z4310⟩,⟨⟨(R u96 (R u87 Z1213 87) 96),Z6214,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2261,(R Z7379 u46 46),Z2261,Z2261⟩,(R Z3104 u128 128),(R (R Z4849 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4883 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1311,Z6378,Z1311,Z1311⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R Z7460 u64 64) u95 95) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z5353 u106 106),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1726,(R Z6814 u46 46),Z1726,Z1726⟩,⟨Z2649,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z2649,Z2649⟩,Z3710⟩,⟨⟨(R u4 Z566 4),(R Z5714 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1959,(R (R Z7000 u64 64) u128 128),Z1959,Z1959⟩,(R u53 Z2762 53),Z3882⟩,⟨⟨(R u87 Z950 87),Z5958,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z7193 u95 95),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u57 Z2952 57),Z4609⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4899 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u27 Z1363 27),(R Z6517 u46 46),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z7542 u46 46),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3375⟩,⟨⟨(R u4 Z353 4),(R Z5380 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1803,Z6861,Z1803,Z1803⟩,⟨Z2691,(R (R Z7849 u46 46) u47 47),Z2691,Z2691⟩,Z3737⟩,⟨⟨Z655,(R Z5771 u106 106),Z655,Z655⟩,⟨(R Z2001 u47 47),Z7057,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u117 Z2833 117),(R Z4033 u78 78)⟩,⟨⟨(R u68 Z1004 68),Z6030,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2212 u47 47),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4759 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5134 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R Z6670 u64 64) u128 128),(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R (R u93 Z1496 93) u95 95) u125 125)⟩,⟨Z2495,(R (R Z7651 u64 64) u128 128),Z2495,Z2495⟩,Z3495⟩,⟨⟨(R u65 Z421 65),Z5409,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u4 Z1838 4),(R Z6892 u95 95),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2713,Z3789⟩,⟨⟨(R u15 Z711 15),Z5806,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z2029,(R Z7114 u46 46),Z2029,Z2029⟩,Z2891,(R Z4187 u86 86)⟩,⟨⟨Z1102,Z6146,Z1102,Z1102⟩,⟨Z2239,(R (R Z7352 u64 64) u128 128),Z2239,Z2239⟩,(R Z3074 u64 64),(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5164 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1646 96),(R (R Z6747 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2585,(R (R Z7737 u46 46) u95 95),Z2585,Z2585⟩,Z3635⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5669 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u117 Z1900 117),(R (R Z6931 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2737 117),Z3840⟩,⟨⟨(R u65 Z840 65),Z5851,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2064,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2064,Z2064⟩,(R u121 Z2932 121),Z4507⟩,⟨⟨(R u96 Z1228 96),Z6254,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2268,(R (R Z7391 u64 64) u128 128),Z2268,Z2268⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z4858 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4887 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1326,(R (R Z6398 u64 64) u128 128),Z1326,Z1326⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z7483 u46 46) u47 47),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3317⟩,⟨⟨(R u87 Z323 87),Z5360,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1744,(R Z6835 u46 46),Z1744,Z1744⟩,⟨Z2661,(R (R Z7812 u46 46) u47 47),Z2661,Z2661⟩,Z3718⟩,⟨⟨(R u68 Z581 68),Z5739,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1965,(R (R Z7015 u64 64) u128 128),Z1965,Z1965⟩,(R u117 Z2782 117),(R (R Z3978 u78 78) u86 86)⟩,⟨⟨(R u4 Z973 4),Z5974,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z7214 u64 64) u128 128),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u57 Z2956 57),Z4683⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4903 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1394,(R Z6554 u46 46),Z1394,Z1394⟩,⟨Z2472,(R (R Z7560 u64 64) u128 128),Z2472,Z2472⟩,Z3382⟩,⟨⟨(R u68 Z367 68),Z5388,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1815,(R Z6870 u46 46),Z1815,Z1815⟩,Z2695,Z3758⟩,⟨⟨Z663,(R Z5776 u106 106),Z663,Z663⟩,⟨Z2010,Z7071,Z2010,Z2010⟩,(R u117 Z2843 117),(R Z4041 u78 78)⟩,⟨⟨(R u68 Z1012 68),Z6074,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2219,Z7299,Z2219,Z2219⟩,(R u57 Z3013 57),(R (R Z4765 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5147 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1500,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1500,Z1500⟩,⟨(R Z2505 u128 128),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3550⟩,⟨⟨(R u65 Z428 65),Z5414,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u68 Z1854 68),Z6902,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2717,Z3803⟩,⟨⟨(R u15 Z719 15),Z5810,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2038,Z7122,Z2038,Z2038⟩,Z2904,Z4291⟩,⟨⟨(R (R u87 (R Z1176 u85 85) 87) u95 95),(R Z6158 u47 47),(R (R u87 (R Z1176 u85 85) 87) u95 95),(R (R u87 (R Z1176 u85 85) 87) u95 95)⟩,⟨Z2243,(R Z7362 u95 95),Z2243,Z2243⟩,Z3092,(R Z4840 u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5176 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z6770 u95 95),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2607,(R (R Z7747 u64 64) u128 128),Z2607,Z2607⟩,Z3644⟩,⟨⟨(R Z543 u91 91),Z5676,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1924,Z6938,Z1924,Z1924⟩,(R u117 Z2744 117),Z3860⟩,⟨⟨Z873,Z5861,Z873,Z873⟩,⟨Z2071,(R Z7154 u46 46),Z2071,Z2071⟩,(R u121 Z2937 121),(R Z4555 u106 106)⟩,⟨⟨(R u121 (R u93 Z1279 93) 121),(R Z6278 u46 46),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2276,(R (R Z7397 u64 64) u128 128),Z2276,Z2276⟩,Z3203,(R (R Z4863 u78 78) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19954 ok19954)
