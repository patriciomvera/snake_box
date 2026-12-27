import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28766 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 9298140900131284402234) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323589) (lf 124809066020952) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 1044957171957956668) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812045835) (lf 15033491552) (lf 1812045835) (lf 1812045835)) (node (lf 12282405043) (lf 139652339056726) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 999900281875922958) (lf 122609976533143) (lf 122609976533143)) (lf 17114783927)) (node (node (lf 1220629) (lf 981902372551442478) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 1022395190134030348) (lf 3825639465) (lf 3825639465)) (node (lf 123710025179345) (lf 999902481436082198) (lf 123710025179345) (lf 123710025179345)) (lf 3178773)) (node (node (lf 103364831690900) (lf 139650057355316) (lf 103364831690900) (lf 103364831690900)) (node (lf 14161633475) (lf 1022431474957811738) (lf 14161633475) (lf 14161633475)) (node (lf 1080992019110461640) (lf 7969885240535582031904) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211601))) (node (node (node (lf 1204363) (lf 8926117934) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 126457528238156) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434573) (lf 7674512144379207122956) (lf 62127843434573) (lf 62127843434573)) (node (lf 974965) (lf 127556503011396) (lf 974965) (lf 974965))) (node (node (lf 1207006482650996740) (lf 17046741118) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 93091568025198314593337364) (lf 15301804132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900407449987383320) (lf 108861181181966) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2056411)) (node (node (lf 963853893275631750) (lf 1135032458745249838) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 15234859020) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280644) (lf 7231844337501482516506) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227941)) (node (node (lf 794657) (lf 1135006070466347060) (lf 794657) (lf 794657)) (node (lf 98531217821732469624815622) (lf 16845635616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 103365099356196) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755))) (node (node (node (lf 122887) (lf 1080962875541815348) (lf 122887) (lf 122887)) (node (lf 15906152589) (lf 1035940072535146572) (lf 15906152589) (lf 15906152589)) (node (lf 1008921229187940496) (lf 114358605185036) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023651) (lf 1818716) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 1008905279020367918) (lf 3288473615) (lf 3288473615)) (node (lf 31339772698647) (lf 9298140915524447191126) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066955) (lf 87970862596116) (lf 122610245066955) (lf 122610245066955)) (lf 1720444884832141422)) (node (node (lf 12416393367) (lf 9297978767246163886132) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 9530466318) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798918) (lf 999917874867535898) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522871)) (node (node (lf 125905424130211) (lf 8486466144289054965814) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047094345) (lf 1022431476434206768) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 103365904662576) (lf 1941613) (lf 1941613)) (lf 3408231))) (node (node (node (lf 1253511) (lf 13691297868) (lf 1253511) (lf 1253511)) (node (lf 11142328842320922066958) (lf 119854821228622) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1761367) (lf 693632414114856974) (lf 1761367) (lf 1761367)) (lf 16980549813)) (node (node (lf 14027071633) (lf 1135019264605519918) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 9298194960918998990938) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862875) (lf 693636812161368086) (lf 140202833862875) (lf 140202833862875)) (lf 3514795)) (node (node (lf 14698111115) (lf 12080234548) (lf 14698111115) (lf 14698111115)) (node (lf 4094107697) (lf 1022407285433204758) (lf 4094107697) (lf 4094107697)) (node (lf 62129454243913) (lf 999900283083882528) (lf 62129454243913) (lf 62129454243913)) (lf 3195205)) (node (node (lf 8486322021408760414342) (lf 1080966172667134010) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107521091) (lf 16845865020) (lf 6107521091) (lf 6107521091)) (node (lf 1941709) (lf 108863999754296) (lf 1941709) (lf 1941709)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 9372026955618059157562) (lf 15637749925) (lf 15637749925)) (node (lf 936861435992506508) (lf 1859676) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312604388730732592) (lf 13289111622) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403029131) (lf 15436128358) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 131956025983066) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 999902480899211278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66527500640313)) (node (node (lf 1243022086067363844) (lf 117655797940270) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101717107974313) (lf 1022405085738827788) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709958062288) (lf 122058542596118) (lf 123709958062288) (lf 123709958062288)) (lf 3293461)) (node (node (lf 2214813719) (lf 963869284357554228) (lf 2214813719) (lf 2214813719)) (node (lf 11953832472922519257092) (lf 1022408385615937568) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1080992019110232232) (lf 114359947362336) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424599))) (node (node (node (lf 1597587) (lf 126452763508782) (lf 1597587) (lf 1597587)) (node (lf 11879669901) (lf 139651667968076) (lf 11879669901) (lf 11879669901)) (node (lf 62128917192781) (lf 6493974566855176880140) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 14899789894) (lf 974947) (lf 974947))) (node (node (lf 1679501) (lf 1080983764853276679) (lf 1679501) (lf 1679501)) (node (lf 103915996995749) (lf 15436021862) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008925627905540248) (lf 122055320895502) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 68726792364093)) (node (node (lf 1677910037) (lf 1135039055815114798) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 1022405085873045518) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132901) (lf 87971265249306) (lf 130307766132901) (lf 130307766132901)) (lf 3309863)) (node (node (lf 2617548835) (lf 963870381587415094) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 1022425978070679588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 96768163708966) (lf 1941707) (lf 1941707)) (lf 3318163))) (node (node (node (lf 1171591) (lf 12214919222) (lf 1171591) (lf 1171591)) (node (lf 1062946280492531852) (lf 14630469710) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8855446076609772716176) (lf 127552744914956) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1859795)) (node (node (lf 5435957261) (lf 12214255662) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968597014) (lf 8486529212276024311894) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1126021967331868826) (lf 855785094202720276) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 140204310388927)) (node (node (lf 14563877013) (lf 8043618184630142189620) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 1022407285298987028) (lf 16980091067) (lf 16980091067)) (node (lf 131407277777063) (lf 14899429402) (lf 131407277777063) (lf 131407277777063)) (lf 3473723)) (node (node (lf 12148088997) (lf 981884782378696758) (lf 12148088997) (lf 12148088997)) (node (lf 14564270279) (lf 16845766704) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 114361021104176) (lf 8389501029) (lf 8389501029)) (lf 3539303))) (node (node (node (lf 1253509) (lf 1089614) (lf 1253509) (lf 1253509)) (node (lf 7583703087) (lf 1135030259721961550) (lf 7583703087) (lf 7583703087)) (node (lf 12618104419007622332438) (lf 7674566188674247294990) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523817079)) (node (node (lf 1812111379) (lf 123151745400878) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8486529217773582450784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144037465621479638) (lf 7969714098252183502870) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211529)) (node (node (lf 10805797013) (lf 1035926877187457076) (lf 10805797013) (lf 10805797013)) (node (lf 175925887434800) (lf 1022420479572934678) (lf 175925887434800) (lf 175925887434800)) (node (lf 62129454227529) (lf 846764697050382368) (lf 62129454227529) (lf 62129454227529)) (lf 3162439)) (node (node (lf 2751782949) (lf 119859250413626) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 1022425980218163268) (lf 14698504387) (lf 14698504387)) (node (lf 7584211023) (lf 14899675192) (lf 7584211023) (lf 7584211023)) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 13690847308) (lf 1400875) (lf 1400875)) (node (lf 1062963875027648652) (lf 15571116136) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057660081) (lf 1818814) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624270987) (lf 16107233392) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 125359358771296) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 936853185627815950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13872496543862660726840)) (node (node (lf 1237015) (lf 119854821228590) (lf 1237015) (lf 1237015)) (node (lf 101717040857240) (lf 1022418279878557708) (lf 101717040857240) (lf 101717040857240)) (node (lf 827491) (lf 999917874599100438) (lf 827491) (lf 827491)) (lf 3277079)) (node (node (lf 157232310468630) (lf 981883682867068980) (lf 157232310468630) (lf 157232310468630)) (node (lf 918844288368394372) (lf 1022424878290599968) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1007725) (lf 122056528855072) (lf 1007725) (lf 1007725)) (lf 3211609))) (node (node (node (lf 106501) (lf 837768495663366196) (lf 106501) (lf 106501)) (node (lf 12685025445) (lf 9371927886321861476428) (lf 12685025445) (lf 12685025445)) (node (lf 101553901350691461164236816) (lf 7674584201973245181964) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 122059750080592) (lf 811059) (lf 811059))) (node (node (lf 81605370723237347941498886) (lf 1135039056419192944) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025301) (lf 138554572243056) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866572952) (lf 127552879132686) (lf 123159866572952) (lf 123159866572952)) (lf 14020088513050138345532)) (node (node (lf 2214797333) (lf 1144052852273938478) (lf 2214797333) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 1022425976594284558) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134705543946405) (lf 101165404979226) (lf 134705543946405) (lf 134705543946405)) (lf 3506479)) (node (node (lf 12013854883) (lf 123157516910646) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 15235055652) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 103365233573926) (lf 1958091) (lf 1958091)) (lf 3473761))) (node (node (node (lf 139271) (lf 12483354682) (lf 139271) (lf 139271)) (node (lf 26941189349415) (lf 16107044942) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107586627) (lf 855766402102116366) (lf 6107586627) (lf 6107586627)) (lf 2007157)) (node (node (lf 9731956877) (lf 1135007169977434158) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 9298194958719975735382) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 103364025614356) (lf 53332555817037) (lf 53332555817037)) (lf 1148555360443678910)) (node (node (lf 7969822190145161576596) (lf 112162266251316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 1022420479438716948) (lf 16980091061) (lf 16980091061)) (node (lf 9076870068535266394310) (lf 6789149504627947126816) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277117)) (node (node (lf 1368103) (lf 9298239977124063477814) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 1022435875017654328) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 127555160834096) (lf 16980517101) (lf 16980517101)) (lf 3441003))) (node (node (node (lf 1384593) (lf 125353251864654) (lf 1384593) (lf 1384593)) (node (lf 16174686353) (lf 139646433427534) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 87970459942926) (lf 135804653084887) (lf 135804653084887)) (lf 8523800679)) (node (node (lf 12013707411) (lf 14362001454) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 9372081019704308629600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 999890386807996438) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 12684845205) (lf 117659824472116) (lf 12684845205) (lf 12684845205)) (node (lf 1597507) (lf 124804636835862) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 122058542678048) (lf 66528037642313) (lf 66528037642313)) (lf 3342663)) (node (node (lf 3288670245) (lf 131953878499386) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140421) (lf 124809469542470) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 107764756545596) (lf 7449927727) (lf 7449927727)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 117656670355463) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 117661435084876) (lf 3959775267) (lf 3959775267)) (node (lf 12322920481182758518798) (lf 999877191997177868) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8892402629997261095088) (lf 114362363281476) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1155085) (lf 16912449541) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 138553498501216) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882073) (lf 12751847438) (lf 66526426882073) (lf 66526426882073)) (lf 1007707)) (node (node (lf 100615582834835) (lf 1135030259721961518) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 1022435872064864268) (lf 1531963) (lf 1531963)) (node (lf 1859779) (lf 1044957169407819798) (lf 1859779) (lf 1859779)) (lf 3490079)) (node (node (lf 1318945) (lf 8855446060660679245876) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 124805307924512) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 127554087092256) (lf 909387) (lf 909387)) (lf 3342681))) (node (node (node (lf 1155205) (lf 12080701492) (lf 1155205) (lf 1155205)) (node (lf 15906349233) (lf 8486529206778466173004) (lf 15906349233) (lf 15906349233)) (node (lf 123709085556881) (lf 103363488743436) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056437) (lf 122060286951512) (lf 2056437) (lf 2056437))) (node (node (lf 9597698182) (lf 98961281417262) (lf 9597698182) (lf 9597698182)) (node (lf 9002839869819446395028) (lf 139654889193596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388745191374874) (lf 82473304375316) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 139105000128700)) (node (node (lf 5972959257) (lf 100067638165556) (lf 5972959257) (lf 5972959257)) (node (lf 8389107771) (lf 124809469083662) (lf 8389107771) (lf 8389107771)) (node (lf 9003056068993060733092) (lf 122058542628890) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359031)) (node (node (lf 10773132748219717271556) (lf 12214796342) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436416069) (lf 1022435873809694758) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 7674674293757002055728) (lf 2056395) (lf 2056395)) (lf 3391845))) (node (node (node (lf 598033) (lf 1135009369605242938) (lf 598033) (lf 598033)) (node (lf 11142049619144025096206) (lf 1035945568885194830) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14430134419) (lf 999881590177972238) (lf 14430134419) (lf 14430134419)) (lf 8389566565)) (node (node (lf 10805715085) (lf 981896874993221678) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 9371954915616207143002) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846489067610) (lf 9932865556) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3162371)) (node (node (lf 6107389979) (lf 8486421107193269551156) (lf 6107389979) (lf 6107389979)) (node (lf 139650796044470) (lf 1044959918052671508) (lf 139650796044470) (lf 139650796044470)) (node (lf 1908841) (lf 7674638256163890004000) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 100616656707747) (lf 8265060181606887161914) (lf 100616656707747) (lf 100616656707747)) (node (lf 1663051) (lf 1022435875286089788) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 103366441533496) (lf 15906676941) (lf 15906676941)) (lf 3285391))) (node (node (node (lf 1646761) (lf 14630821978) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 91268994875406) (lf 122609976631495) (lf 122609976631495)) (lf 7986798647)) (node (node (lf 14161207443) (lf 16107044910) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 9298240003512342544486) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287299617) (lf 999900282412793878) (lf 53332287299617) (lf 53332287299617)) (lf 3260685)) (node (node (lf 12684894349) (lf 126455917625396) (lf 12684894349) (lf 12684894349)) (node (lf 13624713411) (lf 16845553686) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404873) (lf 7969876233336327274528) (lf 132506789404873) (lf 132506789404873)) (lf 3408207)) (node (node (lf 7046832169) (lf 8855401027962940342330) (lf 7046832169) (lf 7046832169)) (node (lf 51132458639373) (lf 124808529150032) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 114361826410556) (lf 16175194343) (lf 16175194343)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 9298167921729048674362) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 124809469689944) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 14899707964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812062219) (lf 15301910628) (lf 1812062219) (lf 1812062219)) (node (lf 12550840499) (lf 123159932829786) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068439) (lf 101164599672846) (lf 135804653068439) (lf 135804653068439)) (lf 16577781975)) (node (node (lf 10182836929063844724740) (lf 1008923970718318638) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639541) (lf 1022398488668962828) (lf 8120639541) (lf 8120639541)) (node (lf 123710025179297) (lf 103364159832086) (lf 123710025179297) (lf 123710025179297)) (lf 3195157)) (node (node (lf 103364831690892) (lf 8043744285419708792884) (lf 103364831690892) (lf 103364831690892)) (node (lf 8338874188302428700867) (lf 124804905271322) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110461608) (lf 8560181050895361425440) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244369))) (node (node (node (lf 1335435) (lf 1089582) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 131955086458956) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 81373255860236) (lf 62128917192783) (lf 62128917192783)) (node (lf 958563) (lf 114362497499206) (lf 958563) (lf 958563))) (node (node (lf 1155211) (lf 17046757502) (lf 1155211) (lf 1155211)) (node (lf 93091568007182266614972436) (lf 138553766936676) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622509769) (lf 114358739402766) (lf 123709622509769) (lf 123709622509769)) (lf 2056379)) (node (node (lf 963870386017198214) (lf 1080990361923141678) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11585104749883086422042) (lf 1022398488803180558) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280612) (lf 7969714100451206758426) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260709)) (node (node (lf 15100813465) (lf 102266795671606) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044291) (lf 1022408385884373028) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 12752027684) (lf 1958125) (lf 1958125)) (lf 3490139))) (node (node (node (lf 188423) (lf 98964972961844) (lf 188423) (lf 188423)) (node (lf 15906349197) (lf 1144026463994839116) (lf 15906349197) (lf 15906349197)) (node (lf 1080978823225868432) (lf 118756651761676) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023635) (lf 15570108508) (lf 2023635) (lf 2023635))) (node (node (lf 5435957263) (lf 1080962874132037678) (lf 5435957263) (lf 5435957263)) (node (lf 11437233557518980268054) (lf 8486511197877514797142) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 122610245066907) (lf 90169885884436) (lf 122610245066907) (lf 122610245066907)) (lf 210015244730486)) (node (node (lf 14563877015) (lf 7527109350565335220276) (lf 14563877015) (lf 14563877015)) (node (lf 12685107381) (lf 16845488142) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798886) (lf 118757591285786) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 12148056227) (lf 8855401025763917086774) (lf 12148056227) (lf 12148056227)) (node (lf 7047159881) (lf 1022435874480783408) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 12752126000) (lf 7584194661) (lf 7584194661)) (lf 3424615))) (node (node (node (lf 1384583) (lf 13690830855) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 1135026961187029070) (lf 1450033) (lf 1450033)) (node (lf 48934106587159) (lf 84671925010446) (lf 48934106587159) (lf 48934106587159)) (lf 16443547829)) (node (node (lf 14027202705) (lf 639022) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 9298239996915272777818) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862871) (lf 84672461881366) (lf 140202833862871) (lf 140202833862871)) (lf 3547567)) (node (node (lf 14698373275) (lf 963869282075787316) (lf 14698373275) (lf 14698373275)) (node (lf 4094107681) (lf 1022408384944848918) (lf 4094107681) (lf 4094107681)) (node (lf 66527500755017) (lf 8560118000500578123808) (lf 66527500755017) (lf 66527500755017)) (lf 3227973)) (node (node (lf 1035927981128999046) (lf 102262635085882) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13758980291) (lf 114361960783952) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 114361557975096) (lf 1957999) (lf 1957999)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 12416589993) (lf 1135009369001230394) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 127558584352872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192074449) (lf 13960200272) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13624254603) (lf 15436144742) (lf 13624254603) (lf 13624254603)) (node (lf 12282388643) (lf 14630715482) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 103363622961166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872496543863466164312)) (node (node (lf 12147925139) (lf 1135024762163740718) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974297) (lf 1022407284762116108) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709958062240) (lf 12751912982) (lf 123709958062240) (lf 123709958062240)) (lf 3326229)) (node (node (lf 2214813711) (lf 9298122882434240004148) (lf 2214813711) (lf 2214813711)) (node (lf 11953940559313576148996) (lf 1022413883174158368) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080992018976014504) (lf 972865486616985632) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473751))) (node (node (node (lf 1597603) (lf 131950321729582) (lf 1597603) (lf 1597603)) (node (lf 12684976293) (lf 8486466156383682871372) (lf 12684976293) (lf 12684976293)) (node (lf 62127843418129) (lf 7674566187574735667212) (lf 62127843418129) (lf 62127843418129)) (node (lf 974931) (lf 127556637229126) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 1035951068658057312) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 138553901154406) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866687640) (lf 9530212366) (lf 123159866687640) (lf 123159866687640)) (lf 14020088513050675347548)) (node (node (lf 2214797335) (lf 1144046255204073518) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 1022407284896333838) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134705812644037) (lf 91269800181786) (lf 134705812644037) (lf 134705812644037)) (lf 3359023)) (node (node (lf 11208532131) (lf 100063611830326) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575462789254) (lf 1022431475628900388) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941675) (lf 7969822193439333613606) (lf 1941675) (lf 1941675)) (lf 3375457))) (node (node (node (lf 1237127) (lf 1026920779524898870) (lf 1237127) (lf 1237127)) (node (lf 1062952877965000844) (lf 15033172046) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1728595) (lf 5682263785514463297550) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 3288604689) (lf 963870381587218478) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 1026938370838528086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126021967331803290) (lf 7969822183543728963604) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 140204310257855)) (node (node (lf 12416458905) (lf 8412553066105004310580) (lf 12416458905) (lf 12416458905)) (node (lf 16980091067) (lf 1022408384810631188) (lf 16980091067) (lf 16980091067)) (node (lf 128108608413863) (lf 127553684439066) (lf 128108608413863) (lf 128108608413863)) (lf 3506491)) (node (node (lf 15369314469) (lf 9298167919530025418806) (lf 15369314469) (lf 15369314469)) (node (lf 15638012103) (lf 1022420481854636088) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 118759067680816) (lf 7315693645) (lf 7315693645)) (lf 3309929))) (node (node (node (lf 1384581) (lf 638983) (lf 1384581) (lf 1384581)) (node (lf 7583703081) (lf 1135033558256894030) (lf 7583703081) (lf 7583703081)) (node (lf 122610110882003) (lf 7969714093854136991758) (lf 122610110882003) (lf 122610110882003)) (lf 8121147495)) (node (node (lf 1812127763) (lf 131948912164910) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 8855464099248444571744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139653010940122) (lf 720658409925640214) (lf 139653010940122) (lf 139653010940122)) (lf 3227913)) (node (node (lf 10805797005) (lf 1080962874132250676) (lf 10805797005) (lf 10805797005)) (node (lf 175925887434784) (lf 1022425977131155478) (lf 175925887434784) (lf 175925887434784)) (node (lf 62129454227497) (lf 999902482107170848) (lf 62129454227497) (lf 62129454227497)) (lf 3211591)) (node (node (lf 3288670247) (lf 123157785346106) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 15235317828) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 127555697705016) (lf 7584210991) (lf 7584210991)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 3154468899) (lf 1035940071326990412) (lf 3154468899) (lf 3154468899)) (node (lf 44535523106831) (lf 5903597691702104670220) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789224625) (lf 15570813032) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476885643) (lf 1089656) (lf 11476885643) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 126458870415456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 972881982646845454) (lf 1777753) (lf 1777753)) (lf 13872496542763149099064)) (node (node (lf 3691175955) (lf 1135026961187029038) (lf 3691175955) (lf 3691175955)) (node (lf 833265998702641304) (lf 1022420478901846028) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 843875) (lf 118757322850326) (lf 843875) (lf 843875)) (lf 3326231)) (node (node (lf 157232310468622) (lf 9298140896832749518900) (lf 157232310468622) (lf 157232310468622)) (node (lf 8412634141899923931268) (lf 1022425977802244128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 10738171936) (lf 893003) (lf 893003)) (lf 3227993))) (node (node (node (lf 172037) (lf 98964972617780) (lf 172037) (lf 172037)) (node (lf 11879620749) (lf 1008918474770874444) (lf 11879620749) (lf 11879620749)) (node (lf 123709085556937) (lf 7674638245168773726220) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 13959397456) (lf 679987) (lf 679987))) (node (node (lf 79174434898054) (lf 138547391594616) (lf 79174434898054) (lf 79174434898054)) (node (lf 6936804533563976614036) (lf 139654083887216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 5682272796012252938260) (lf 1794139) (lf 1794139)) (lf 114852565098911132447113276)) (node (node (lf 3825410069) (lf 6863008549512073887796) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 1022431474152505358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229124) (lf 103364428267546) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522863)) (node (node (lf 8338730055520019054755) (lf 125356540198966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 1022424878693253158) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 12752044070) (lf 1958059) (lf 1958059)) (lf 3490145))) (node (node (node (lf 335879) (lf 1026922978548154426) (lf 335879) (lf 335879)) (node (lf 26941189349391) (lf 983118) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107586579) (lf 7231799294908138962958) (lf 6107586579) (lf 6107586579)) (lf 8389599349)) (node (node (lf 10805715087) (lf 12482723886) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091751) (lf 9298239994716249522262) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725987057755) (lf 12751896596) (lf 68725987057755) (lf 68725987057755)) (lf 1148555360443547838)) (node (node (lf 1269787) (lf 8043699249423435006004) (lf 1269787) (lf 1269787)) (node (lf 2072765) (lf 1022425976996937748) (lf 2072765) (lf 2072765)) (node (lf 9076870068535266394278) (lf 7969741125347505913888) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3350935)) (node (node (lf 56628540203047) (lf 1135007169977974838) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335817) (lf 1044959920468590648) (lf 14564335817) (lf 14564335817)) (node (lf 16175177933) (lf 855787295641927736) (lf 16175177933) (lf 16175177933)) (lf 3457387))) (node (node (node (lf 1646737) (lf 14362386518) (lf 1646737) (lf 1646737)) (node (lf 131953274978448) (lf 1144052852273938510) (lf 131953274978448) (lf 131953274978448)) (node (lf 122610110881943) (lf 7674584203072756809742) (lf 122610110881943) (lf 122610110881943)) (lf 8523800663)) (node (node (lf 14161191059) (lf 14630469678) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 9298194966416557129828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800657) (lf 91269531746326) (lf 53332555800657) (lf 53332555800657)) (lf 3178765)) (node (node (lf 12684845197) (lf 119858847760436) (lf 12684845197) (lf 12684845197)) (node (lf 4765294659) (lf 124809469149206) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642281) (lf 12751994912) (lf 66528037642281) (lf 66528037642281)) (lf 3391821)) (node (node (lf 3825541157) (lf 12483231802) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 1044959921408114758) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 108864268189756) (lf 8523735119) (lf 8523735119)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 98964972404782) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 119860458373196) (lf 1400995) (lf 1400995)) (node (lf 12322920480632667160590) (lf 78074720927756) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1085498367919390896) (lf 118760409858116) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1206973497100812292) (lf 16912523388) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339638464533) (lf 139653010145376) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210438467608) (lf 999906878945787918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1007675)) (node (node (lf 118209782161559) (lf 1035953265466703918) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104750433446281258) (lf 124803965747212) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1859747) (lf 14899396630) (lf 1859747) (lf 1859747)) (lf 3522847)) (node (node (lf 270361) (lf 8486529193584326639668) (lf 270361) (lf 270361)) (node (lf 56630151028807) (lf 124809469231136) (lf 56630151028807) (lf 56630151028807)) (node (lf 909355) (lf 7674593222366639472676) (lf 909355) (lf 909355)) (lf 3359067))) (node (node (node (lf 1220741) (lf 981883683739484212) (lf 1220741) (lf 1220741)) (node (lf 15906250893) (lf 8855464088253328293964) (lf 15906250893) (lf 15906250893)) (node (lf 132506252353737) (lf 12751831052) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007267) (lf 14496268376) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 12080021550) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 8412697199984778100822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696388745191309338) (lf 5903651739295679725588) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 139105000063164)) (node (node (lf 5973155865) (lf 7896026217641687826484) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860085) (lf 1044959917650018318) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074083391570215076) (lf 12751945754) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408183)) (node (node (lf 10773348921001831055364) (lf 138550679928886) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286981) (lf 1044959919260631078) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 999900284157624368) (lf 2056363) (lf 2056363)) (lf 3424613))) (node (node (node (lf 598057) (lf 1135009369739460666) (lf 598057) (lf 598057)) (node (lf 11142328842871013457958) (lf 1080981565829988430) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14698569923) (lf 82472901722126) (lf 14698569923) (lf 14698569923)) (lf 8389566517)) (node (node (lf 11879456909) (lf 1008918473160097838) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 8855464095949909688410) (lf 135802102669463) (lf 135802102669463)) (node (lf 1567320846287716428) (lf 127553281785876) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3195139)) (node (node (lf 12550627475) (lf 8855355988668131672116) (lf 12550627475) (lf 12550627475)) (node (lf 139650796044470) (lf 15234924564) (lf 139650796044470) (lf 139650796044470)) (node (lf 62129454243941) (lf 999895885037305888) (lf 62129454243941) (lf 62129454243941)) (lf 3473729)) (node (node (lf 127005875298467) (lf 9298077849736501100602) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302231115) (lf 124807186972732) (lf 5302231115) (lf 5302231115)) (node (lf 1941733) (lf 12752191544) (lf 1941733) (lf 1941733)) (lf 3375473))) (node (node (node (lf 7379454317793767374980) (lf 14630469639) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959873587) (lf 131955757547606) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 7674638246268285353998) (lf 122609976631447) (lf 122609976631447)) (lf 7986667575)) (node (node (lf 12013756563) (lf 983086) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 1135033558257041510) (lf 8120639543) (lf 8120639543)) (node (lf 1585320401323098144) (lf 101165136543766) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3293453)) (node (node (lf 12684796045) (lf 131953475846196) (lf 12684796045) (lf 12684796045)) (node (lf 14161584323) (lf 1022405086678351898) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404841) (lf 999906880153747488) (lf 132506789404841) (lf 132506789404841)) (lf 3457359)) (node (node (lf 7046897705) (lf 9298122885732774887482) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947140) (lf 124809469624400) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114734831) (lf 999917877149237308) (lf 17114734831) (lf 17114734831)) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 9298185936127558189114) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 1044959922616074328) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992432) (lf 127555966140476) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5033385995) (lf 15301640199) (lf 5033385995) (lf 5033385995)) (node (lf 12148170915) (lf 125358956118106) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 855787292823355406) (lf 135804116066455) (lf 135804116066455)) (lf 16577781943)) (node (node (lf 1243006692703223812) (lf 1035945568885194798) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8120639529) (lf 1022399588180606988) (lf 8120639529) (lf 8120639529)) (node (lf 123710025113761) (lf 972881983183716374) (lf 123710025113761) (lf 123710025113761)) (lf 3227925)) (node (node (lf 103364428988556) (lf 8486466143189543338036) (lf 103364428988556) (lf 103364428988556)) (node (lf 1613893) (lf 15234973722) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 108862389141536) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260753))) (node (node (node (lf 1597579) (lf 1105966) (lf 1597579) (lf 1597579)) (node (lf 11879669925) (lf 13691191372) (lf 11879669925) (lf 11879669925)) (node (lf 62127843434513) (lf 999881590043754508) (lf 62127843434513) (lf 62127843434513)) (node (lf 958547) (lf 118760544075846) (lf 958547) (lf 958547))) (node (node (lf 13758472331) (lf 1135024762163740677) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740197) (lf 139653278580836) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509721) (lf 999917874062229518) (lf 123709622509721) (lf 123709622509721)) (lf 2072701)) (node (node (lf 963870385950048390) (lf 126451891093550) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105016045559963) (lf 1022399588314824718) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076771388835266596) (lf 720660608948895770) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309861)) (node (node (lf 15100813457) (lf 9297996782744185028662) (lf 15100813457) (lf 15100813457)) (node (lf 963880284776317062) (lf 1022418281489170468) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941731) (lf 7674728330355460833316) (lf 1941731) (lf 1941731)) (lf 3539291))) (node (node (node (lf 319495) (lf 1135006071070359604) (lf 319495) (lf 319495)) (node (lf 846773498378748044) (lf 9372081008709192351820) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1080987069898653840) (lf 9395994636) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023603) (lf 15571075176) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 1135006070465789998) (lf 2214731789) (lf 2214731789)) (node (lf 11437512781245968695334) (lf 8855446079352376918102) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610245001371) (lf 7674638249566820237332) (lf 122610245001371) (lf 122610245001371)) (lf 210015244730478)) (node (node (lf 10805780629) (lf 837768491972378676) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021045) (lf 1022399588717477908) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563297027211302) (lf 122056126201882) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803)) (node (node (lf 15369281699) (lf 963870383869182006) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 124806381666352) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 107763951239216) (lf 8389533805) (lf 8389533805)) (lf 3457383))) (node (node (node (lf 1646727) (lf 1035940073541779532) (lf 1646727) (lf 1646727)) (node (lf 3288719401) (lf 1080987063388209230) (lf 3288719401) (lf 3288719401)) (node (lf 48934106488855) (lf 855771899660337166) (lf 48934106488855) (lf 48934106488855)) (lf 138554908639412)) (node (node (lf 1204243) (lf 117653516173358) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 1135026961187274842) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699612375) (lf 855771900197208086) (lf 140202699612375) (lf 140202699612375)) (lf 3383707)) (node (node (lf 120409073868947) (lf 981883680853704756) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094042145) (lf 1022413882503069718) (lf 4094042145) (lf 4094042145)) (node (lf 66527500754985) (lf 101165807632416) (lf 66527500754985) (lf 66527500754985)) (lf 3260741)) (node (node (lf 1035927981061849222) (lf 1135009369000886330) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698520779) (lf 15235530942) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 118759604551736) (lf 7584211047) (lf 7584211047)) (lf 3506545)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 1144016568390189114) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027697804) (lf 1818723) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507191877809) (lf 14497071192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403045515) (lf 16107044869) (lf 10403045515) (lf 10403045515)) (node (lf 12282388627) (lf 138553095848026) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 882809990099271694) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496543863466164280)) (node (node (lf 12147957909) (lf 1008926169741606958) (lf 12147957909) (lf 12147957909)) (node (lf 833265998702641304) (lf 1022408384273760268) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709957996704) (lf 999906879482658838) (lf 123709957996704) (lf 123709957996704)) (lf 3162391)) (node (node (lf 2214780943) (lf 8265123228703135580212) (lf 2214780943) (lf 2214780943)) (node (lf 11953940561512800755716) (lf 1022418281220735008) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909421) (lf 999917875270189088) (lf 909421) (lf 909421)) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 138547391594542) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967565) (lf 8855419052257054507084) (lf 11476967565) (lf 11476967565)) (node (lf 101553310987325458780586000) (lf 999887087601975308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 999917878491414608) (lf 974899) (lf 974899))) (node (node (lf 3154255887) (lf 1135030260326170720) (lf 3154255887) (lf 3154255887)) (node (lf 101716973625493) (lf 139653412798566) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311374549144) (lf 1044957168870948878) (lf 119311374549144) (lf 119311374549144)) (lf 14020088513050675347516)) (node (node (lf 3825410071) (lf 138546787581998) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 1022413881966198798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705812644005) (lf 96767358402586) (lf 134705812644005) (lf 134705812644005)) (lf 3408175)) (node (node (lf 12013838499) (lf 117659958689846) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575395639430) (lf 1022435873675477028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958115) (lf 828753597075750950) (lf 1958115) (lf 1958115)) (lf 3408225))) (node (node (node (lf 1368199) (lf 1135007170581987382) (lf 1368199) (lf 1368199)) (node (lf 1062952877562298508) (lf 15301640270) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6107619411) (lf 81373390077966) (lf 6107619411) (lf 6107619411)) (lf 1728691)) (node (node (lf 5436088337) (lf 981884780365135918) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 8855473100950141190230) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020317460381850) (lf 101165002326036) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 140203773386943)) (node (node (lf 14563942553) (lf 9297996781644673400884) (lf 14563942553) (lf 14563942553)) (node (lf 1548469) (lf 1022413882368851988) (lf 1548469) (lf 1548469)) (node (lf 131407143297191) (lf 6125057710773940551712) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)) (node (node (lf 15369412773) (lf 1026920778652483638) (lf 15369412773) (lf 15369412773)) (node (lf 14027399365) (lf 1022424879901212728) (lf 14027399365) (lf 14027399365)) (node (lf 8389501005) (lf 11811913776) (lf 8389501005) (lf 8389501005)) (lf 3359083))) (node (node (node (lf 1646725) (lf 1105998) (lf 1646725) (lf 1646725)) (node (lf 7583703057) (lf 1135039055815114830) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748119) (lf 720654011879129102) (lf 119311441748119) (lf 119311441748119)) (lf 8121147479)) (node (node (lf 10134659219) (lf 8053702702) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8855473106447699329120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139653010940118) (lf 999887088273063958) (lf 139653010940118) (lf 139653010940118)) (lf 3260681)) (node (node (lf 12684894363) (lf 98964100202548) (lf 12684894363) (lf 12684894363)) (node (lf 175925887369248) (lf 1022431474689376278) (lf 175925887369248) (lf 175925887369248)) (node (lf 66527500738633) (lf 103364830920736) (lf 66527500738633) (lf 66527500738633)) (lf 3260743)) (node (node (lf 3825541159) (lf 125356808634426) (lf 3825541159) (lf 3825541159)) (node (lf 981896882577490058) (lf 1022431477910601798) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735143) (lf 122058542907452) (lf 8523735143) (lf 8523735143)) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 112158239735884) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551622) (lf 6493893502061884063756) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1085498367919587536) (lf 8560181070686570725444) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624369291) (lf 983047) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 104463134851086) (lf 66526963769431) (lf 66526963769431)) (lf 1024123)) (node (node (lf 5838921751) (lf 1080987063388209198) (lf 5838921751) (lf 5838921751)) (node (lf 101717040758936) (lf 1022425976460066828) (lf 101717040758936) (lf 101717040758936)) (node (lf 1876195) (lf 122055857766422) (lf 1876195) (lf 1876195)) (lf 3359007)) (node (node (lf 157232310435854) (lf 9371927873127721943092) (lf 157232310435854) (lf 157232310435854)) (node (lf 1026930679425286276) (lf 1022431475360464928) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892971) (lf 1044957170078908448) (lf 892971) (lf 892971)) (lf 3277145))) (node (node (node (lf 303109) (lf 12080685108) (lf 303109) (lf 303109)) (node (lf 15906250917) (lf 9298167931624653324364) (lf 15906250917) (lf 15906250917)) (node (lf 132505178579145) (lf 96766418878476) (lf 132505178579145) (lf 132505178579145)) (node (lf 111830139851395718072385586) (lf 14899871824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 79174434898054) (lf 819754091852234798) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002857885867424759972) (lf 16912449656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398278171) (lf 5903633724897170210836) (lf 51133398278171) (lf 51133398278171)) (lf 139105000128748)) (node (node (lf 5972893717) (lf 7527091336166825705524) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 1022435872199081998) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229092) (lf 972881983452151834) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375413)) (node (node (lf 1351717) (lf 126456051843126) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 1022425978204897318) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 11140825126) (lf 1859787) (lf 1859787)) (lf 3514795))) (node (node (node (lf 204817) (lf 1080966174076698682) (lf 204817) (lf 204817)) (node (lf 26941189316623) (lf 16912449614) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 7305586271203111387150) (lf 14698602707) (lf 14698602707)) (lf 8121131109)) (node (node (lf 11879456911) (lf 112155421147182) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091735) (lf 1135024762164019286) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725718605901) (lf 7674728321559367811092) (lf 68725718605901) (lf 68725718605901)) (lf 1148555359906676926)) (node (node (lf 3959644179) (lf 8265060178308352278580) (lf 3959644179) (lf 3959644179)) (node (lf 140200551866551) (lf 1022431474555158548) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076843046387410583718) (lf 8560036935707285307424) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375425)) (node (node (lf 88859811084653856798556166) (lf 918836583800078394) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 15235219512) (lf 15638077641) (lf 15638077641)) (node (lf 1974509) (lf 846777891189915704) (lf 1974509) (lf 1974509)) (lf 3506539))) (node (node (node (lf 1384601) (lf 14362402902) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 119861129461846) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 90169483231246) (lf 119311441649815) (lf 119311441649815)) (lf 8523800631)) (node (node (lf 10403111059) (lf 15033172014) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 9298240002412830916708) (lf 1515577) (lf 1515577)) (node (lf 53332555800609) (lf 999895884366217238) (lf 53332555800609) (lf 53332555800609)) (lf 3195149)) (node (node (lf 10805747853) (lf 123157382692916) (lf 10805747853) (lf 10805747853)) (node (lf 5033730115) (lf 1044959918186889238) (lf 5033730115) (lf 5033730115)) (node (lf 108807751488355205353373736) (lf 7305793446681575456800) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457357)) (node (node (lf 7046766629) (lf 138550948364346) (lf 7046766629) (lf 7046766629)) (node (lf 59929625501773) (lf 15235334214) (lf 59929625501773) (lf 59929625501773)) (node (lf 8523735087) (lf 936852082760745020) (lf 8523735087) (lf 8523735087)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 102263507337262) (lf 1335431) (lf 1335431)) (node (lf 1532075) (lf 123158993305676) (lf 1532075) (lf 1532075)) (node (lf 1712209) (lf 6051198665889813790732) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 13154091076) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9887797105876965343236) (lf 16912449543) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661720085) (lf 126459138850916) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900403601495359512) (lf 107761669537806) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2072827)) (node (node (lf 118209782145171) (lf 1080989262411497518) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104750433446281242) (lf 124809469067276) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1876069) (lf 127553416003606) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 6509830169) (lf 8855464075059188760628) (lf 6509830169) (lf 6509830169)) (node (lf 56630687948871) (lf 1044959918857977888) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 96768029491236) (lf 811051) (lf 811051)) (lf 3391835))) (node (node (node (lf 1351813) (lf 1026919680013271092) (lf 1351813) (lf 1351813)) (node (lf 12684927117) (lf 1026932873280389196) (lf 12684927117) (lf 12684927117)) (node (lf 132506252353681) (lf 107761535320076) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007251) (lf 14899937368) (lf 2007251) (lf 2007251))) (node (node (lf 1140973581) (lf 963869282075574318) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 8486484176279750525014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584816600607743361050) (lf 6789122476433113088020) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2089087)) (node (node (lf 10268893333) (lf 8043600170231632674868) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 9530269710) (lf 8389107765) (lf 8389107765)) (node (lf 1892455) (lf 999907979262738458) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 88255274414891845003001860) (lf 8043744286519220420662) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 15235072038) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 101166881374256) (lf 1663147) (lf 1663147)) (lf 3457381))) (node (node (node (lf 79791760605869320014184452) (lf 112159246368844) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11142328842871013457934) (lf 1135024762163740750) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14698569875) (lf 855768601125404686) (lf 14698569875) (lf 14698569875)) (lf 7852564533)) (node (node (lf 14026940557) (lf 1035940071326973998) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 9298185953719744233562) (lf 105015642841255) (lf 105015642841255)) (node (lf 1567320846489067596) (lf 855768601662275606) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 3260675)) (node (node (lf 14698111123) (lf 9298077846437966217268) (lf 14698111123) (lf 14698111123)) (node (lf 17047216314) (lf 1022401787874983958) (lf 17047216314) (lf 17047216314)) (node (lf 66527500755045) (lf 96767761055776) (lf 66527500755045) (lf 66527500755045)) (lf 3522881)) (node (node (lf 819747502366670982) (lf 12482887738) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6107537483) (lf 12617277500) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 7674728341350577111096) (lf 16980484301) (lf 16980484301)) (lf 3408241))) (node (node (node (lf 1138699) (lf 14630838362) (lf 1138699) (lf 1138699)) (node (lf 3959840803) (lf 14362280022) (lf 3959840803) (lf 3959840803)) (node (lf 118211661586583) (lf 999895883829346318) (lf 118211661586583) (lf 118211661586583)) (lf 17114783975)) (node (node (lf 14161240211) (lf 16912449582) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 1135039055815180400) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401323032608) (lf 855787293360226326) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3326221)) (node (node (lf 846764701211852940) (lf 12080578612) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13624729795) (lf 1022413882771505178) (lf 13624729795) (lf 13624729795)) (node (lf 132506789388489) (lf 8560172043696106668064) (lf 132506789388489) (lf 132506789388489)) (lf 3490127)) (node (node (lf 11342766245) (lf 8855419042361449857082) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 1044959922079203408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 118759872987196) (lf 17114718439) (lf 17114718439)) (lf 3375485))))) (node (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 9298239979323086733370) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027697860) (lf 15235481688) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488510795824) (lf 13154893892) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722763) (lf 15301927012) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 846754801445732366) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577650871)) (node (node (lf 10182836929063844724740) (lf 1080981565829988398) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639513) (lf 1022401787203895308) (lf 8120639513) (lf 8120639513)) (node (lf 123709622460577) (lf 104463671722006) (lf 123709622460577) (lf 123709622460577)) (lf 3277077)) (node (node (lf 103364831641740) (lf 8855401024664405458996) (lf 103364831641740) (lf 103364831641740)) (node (lf 55530505150531) (lf 1022407286104293408) (lf 55530505150531) (lf 55530505150531)) (node (lf 1049465172316979368) (lf 999913477223612448) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342673))) (node (node (node (lf 1335443) (lf 125353251864622) (lf 1335443) (lf 1335443)) (node (lf 12685025451) (lf 138552156323916) (lf 12685025451) (lf 12685025451)) (node (lf 62127843418185) (lf 82472767504396) (lf 62127843418185) (lf 62127843418185)) (node (lf 958515) (lf 13288308806) (lf 958515) (lf 958515))) (node (node (lf 1187981) (lf 1135024762768031830) (lf 1187981) (lf 1187981)) (node (lf 101716973740181) (lf 131956831289446) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687688) (lf 118756785979406) (lf 123159866687688) (lf 123159866687688)) (lf 68727329366109)) (node (node (lf 1253401) (lf 1135033558256893998) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 1022401787338113038) (lf 105015911276699) (lf 105015911276699)) (node (lf 130307766132933) (lf 999887088541499418) (lf 130307766132933) (lf 130307766132933)) (lf 3162407)) (node (node (lf 123156108083344) (lf 112162400469046) (lf 123156108083344) (lf 123156108083344)) (node (lf 1035937878814244998) (lf 1022420480512458788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 127554355527716) (lf 2056429) (lf 2056429)) (lf 3342685))) (node (node (node (lf 581639) (lf 1135006071204577332) (lf 581639) (lf 581639)) (node (lf 1062952877965000868) (lf 14362001486) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1080987069898621072) (lf 14899314700) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2056403)) (node (node (lf 3288473613) (lf 100060793061422) (lf 3288473613) (lf 3288473613)) (node (lf 11437512781245968695318) (lf 9298167937122211463254) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1126021967331868874) (lf 96766955749396) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1720444884832141422)) (node (node (lf 12416393365) (lf 102266661453876) (lf 12416393365) (lf 12416393365)) (node (lf 1548475) (lf 1022405086275698708) (lf 1548475) (lf 1548475)) (node (lf 131407277777095) (lf 10335518746) (lf 131407277777095) (lf 131407277777095)) (lf 3440955)) (node (node (lf 125906229436579) (lf 9298122883533751631926) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 15235153968) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 108863462883376) (lf 7584194637) (lf 7584194637)) (lf 3506535))) (node (node (node (lf 1187973) (lf 638981) (lf 1187973) (lf 1187973)) (node (lf 3288719377) (lf 123153356161102) (lf 3288719377) (lf 3288719377)) (node (lf 12618104419557713788950) (lf 7231844330904412749838) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2023543)) (node (node (lf 1543675923) (lf 119852807864366) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 9372081016405773746266) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269373654) (lf 7231844335302459260950) (lf 123160269373654) (lf 123160269373654)) (lf 3178761)) (node (node (lf 981886983751221386) (lf 1008905279020580916) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 3825606689) (lf 1022418280549646358) (lf 3825606689) (lf 3825606689)) (node (lf 66528037642341) (lf 855787294031314976) (lf 66528037642341) (lf 66528037642341)) (lf 3342661)) (node (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 2056382) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 12348784696) (lf 8523751535) (lf 8523751535)) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 9372080998813587701818) (lf 15637881001) (lf 15637881001)) (node (lf 1062962225558880396) (lf 1859806) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057856721) (lf 1556572) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476787339) (lf 16107217008) (lf 11476787339) (lf 11476787339)) (node (lf 12550824099) (lf 139652607492186) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 891817189354029070) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13872496543863466033208)) (node (node (lf 810731505810817156) (lf 1080983764853276718) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717040857256) (lf 1022413881831981068) (lf 101717040857256) (lf 101717040857256)) (node (lf 123709555343520) (lf 114359276273686) (lf 123709555343520) (lf 123709555343520)) (lf 3211543)) (node (node (lf 1812127759) (lf 8855419039062914973748) (lf 1812127759) (lf 1812127759)) (node (lf 125907840311491) (lf 1022420480244023328) (lf 125907840311491) (lf 125907840311491)) (node (lf 893027) (lf 118757993938976) (lf 893027) (lf 893027)) (lf 3539287))) (node (node (node (lf 1089541) (lf 819754097153851444) (lf 1089541) (lf 1089541)) (node (lf 12684976269) (lf 9298140910026889052236) (lf 12684976269) (lf 12684976269)) (node (lf 101553901283135817486237712) (lf 87970325725196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 118761215164496) (lf 811091) (lf 811091))) (node (node (lf 5301985295) (lf 1135033558995271782) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025317) (lf 16107110512) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905540248) (lf 14899331086) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 14020088513050675216444)) (node (node (lf 5972893719) (lf 139646433427502) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 1022420479036063758) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108474179749) (lf 855785094605373466) (lf 128108474179749) (lf 128108474179749)) (lf 3457327)) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1044959919126413348) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 101166210285606) (lf 2056431) (lf 2056431)) (lf 3440993))) (node (node (node (lf 1630343) (lf 12483338298) (lf 1630343) (lf 1630343)) (node (lf 1062952877964951692) (lf 15435874382) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5839151123) (lf 6124994650483552600078) (lf 5839151123) (lf 5839151123)) (lf 9224480056518695862450)) (node (node (lf 5436219409) (lf 100063611633710) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 1035945570093285462) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 7969840197942238478356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1148555360443678942)) (node (node (lf 14564139161) (lf 918833285265195060) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 1022418280415428628) (lf 16980091061) (lf 16980091061)) (node (lf 135805189808295) (lf 8560027928508030550048) (lf 135805189808295) (lf 135805189808295)) (lf 3244349)) (node (node (lf 8412526037914533249156) (lf 1035927977907241014) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 1022431476971077688) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 14899609648) (lf 16175177957) (lf 16175177957)) (lf 3391851))) (node (node (node (lf 1253521) (lf 119855827861582) (lf 1253521) (lf 1253521)) (node (lf 16174686377) (lf 138546787582030) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 999887087736193038) (lf 122610110881991) (lf 122610110881991)) (lf 8121147447)) (node (node (lf 10403094675) (lf 138546787237934) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 9298240000213807661152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139652943790294) (lf 87970996813846) (lf 139652943790294) (lf 139652943790294)) (lf 3293449)) (node (node (lf 10403094669) (lf 1135006070466002996) (lf 10403094669) (lf 10403094669)) (node (lf 175925618933792) (lf 1022435872735952918) (lf 175925618933792) (lf 175925618933792)) (node (lf 66527500738601) (lf 972881983854805024) (lf 66527500738601) (lf 66527500738601)) (lf 3293511)) (node (node (lf 7046766631) (lf 126456320278586) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 1022435875957178438) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 12752224316) (lf 7449927759) (lf 7449927759)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 3154468875) (lf 1135019264605536332) (lf 3154468875) (lf 3154468875)) (node (lf 12322920481182758551566) (lf 7674485122781442850828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1085498367919587504) (lf 108864805060676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7453250302387237781643) (lf 1106040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 15033368672) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426882121) (lf 122058542530574) (lf 66526426882121) (lf 66526426882121)) (lf 1040507)) (node (node (lf 84023517546404981246148614) (lf 123153356161070) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716906541208) (lf 1022431474018287628) (lf 101716906541208) (lf 101716906541208)) (node (lf 1892579) (lf 10067083286) (lf 1892579) (lf 1892579)) (lf 3408159)) (node (node (lf 157231907782670) (lf 8486511179185817124916) (lf 157231907782670) (lf 157231907782670)) (node (lf 1026932878448541828) (lf 1022435873407041568) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909411) (lf 14899478560) (lf 909411) (lf 909411)) (lf 3293529))) (node (node (node (lf 565253) (lf 12080021511) (lf 565253) (lf 565253)) (node (lf 12685025421) (lf 9371954907919625748556) (lf 12685025421) (lf 12685025421)) (node (lf 132506252353741) (lf 101164465455116) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 127557308317776) (lf 2023669) (lf 2023669))) (node (node (lf 9664848006) (lf 918833285130780718) (lf 9664848006) (lf 9664848006)) (node (lf 9002857885867424759956) (lf 17046683768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696388745191374922) (lf 7969669061156398088212) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1139548161054703804)) (node (node (lf 3825475609) (lf 819754093462863924) (lf 3825475609) (lf 3825475609)) (node (lf 4094124085) (lf 124804099964942) (lf 4094124085) (lf 4094124085)) (node (lf 8707908163813707907236) (lf 104463940157466) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424565)) (node (node (lf 55528894308389) (lf 131953610063926) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028807) (lf 1022431475763118118) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 14899527718) (lf 1859755) (lf 1859755)) (lf 3375461))) (node (node (node (lf 335889) (lf 102263507845178) (lf 335889) (lf 335889)) (node (lf 61026184060967) (lf 17046683726) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134467) (lf 675618015605342222) (lf 14430134467) (lf 14430134467)) (lf 8121131061)) (node (node (lf 14026940559) (lf 13690830894) (lf 14026940559) (lf 14026940559)) (node (lf 135802505339063) (lf 1008926171352268890) (lf 135802505339063) (lf 135802505339063)) (node (lf 68725987057741) (lf 114359142055956) (lf 68725987057741) (lf 68725987057741)) (lf 9408965512754617893054)) (node (node (lf 3959644171) (lf 8412634130898297126964) (lf 3959644171) (lf 3959644171)) (node (lf 12819316918) (lf 1022435872601735188) (lf 12819316918) (lf 12819316918)) (node (lf 9076870067985174806694) (lf 91270202834976) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408193)) (node (node (lf 88859811120682653817520134) (lf 112162668904506) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 1022425979681292348) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 999902483717783608) (lf 16980484325) (lf 16980484325)) (lf 3539307))) (node (node (node (lf 1646745) (lf 14630469637) (lf 1646745) (lf 1646745)) (node (lf 3691421747) (lf 125358687682646) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 7305658328797149446158) (lf 135804250415255) (lf 135804250415255)) (lf 7986798679)) (node (node (lf 12013723795) (lf 15301640238) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 1135032458745413732) (lf 3825655861) (lf 3825655861)) (node (lf 53332555735073) (lf 96767089967126) (lf 53332555735073) (lf 53332555735073)) (lf 3244301)) (node (node (lf 12684894357) (lf 125356405981236) (lf 12684894357) (lf 12684894357)) (node (lf 13356277955) (lf 15234940950) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 7674728328156437577760) (lf 132506789404901) (lf 132506789404901)) (lf 3359055)) (node (node (lf 3825606697) (lf 139650460008506) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 1022435876628267088) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 999913479102660668) (lf 7449731119) (lf 7449731119)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 112155286683653) (lf 1597575) (lf 1597575)) (node (lf 1400971) (lf 125358016593996) (lf 1400971) (lf 1400971)) (node (lf 53331750412365) (lf 7231790286609372577804) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085497268139327664) (lf 14899773508) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1207006482449645572) (lf 16912539772) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93091568025198314593337380) (lf 131956697071716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297584074776) (lf 999907978457432078) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2089211)) (node (node (lf 819738705199775878) (lf 125352379449390) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11585104750433446215706) (lf 1044959917515800588) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 57731139018789) (lf 855771900465643546) (lf 57731139018789) (lf 57731139018789)) (lf 3195173)) (node (node (lf 270353) (lf 9298185932829023305780) (lf 270353) (lf 270353)) (node (lf 98530627489893313900199942) (lf 15235022880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 101166076067876) (lf 614443) (lf 614443)) (lf 3440987))) (node (node (node (lf 1613957) (lf 1035926879402246196) (lf 1613957) (lf 1613957)) (node (lf 15906349221) (lf 8855473095452583051340) (lf 15906349221) (lf 15906349221)) (node (lf 1080987069898653896) (lf 108861046964236) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007219) (lf 127557845188696) (lf 2007219) (lf 2007219))) (node (node (lf 2214731791) (lf 981883680853491758) (lf 2214731791) (lf 2214731791)) (node (lf 1499191) (lf 8855419057754612645974) (lf 1499191) (lf 1499191)) (node (lf 12765696388194831515674) (lf 7969714097152671875092) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1720444884832141422)) (node (node (lf 10805780631) (lf 8264961099116549947444) (lf 10805780631) (lf 10805780631)) (node (lf 1423205656064114740) (lf 15234875406) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 57731273252903) (lf 114359544709146) (lf 57731273252903) (lf 57731273252903)) (lf 3473719)) (node (node (lf 99517145063587) (lf 8265105215404137693238) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973352521) (lf 1022425978875985968) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 999902483180912688) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359079))) (node (node (node (lf 1187975) (lf 13690830853) (lf 1187975) (lf 1187975)) (node (lf 11142328842871013425166) (lf 1080983764853276750) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 981902380672499858) (lf 7231817309306648477710) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980549861)) (node (node (lf 11879587985) (lf 1080976068271767598) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 8855473103149164445786) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195735) (lf 7231817313704694988822) (lf 123710025195735) (lf 123710025195735)) (lf 3416479)) (node (node (lf 12550627467) (lf 9371864822732938641460) (lf 12550627467) (lf 12550627467)) (node (lf 17047216310) (lf 1022405086409916438) (lf 17047216310) (lf 17047216310)) (node (lf 66528037642343) (lf 7969822190140798730272) (lf 66528037642343) (lf 66528037642343)) (lf 3547567)) (node (node (lf 1035920284480454790) (lf 1008908577555464250) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107553867) (lf 15235252284) (lf 6107553867) (lf 6107553867)) (node (lf 2072813) (lf 107764488110136) (lf 2072813) (lf 2072813)) (lf 3441009))) (node (node (node (lf 1006739467) (lf 15033475168) (lf 1006739467) (lf 1006739467)) (node (lf 3959840787) (lf 138552827412566) (lf 3959840787) (lf 3959840787)) (node (lf 135804653068487) (lf 96766553096206) (lf 135804653068487) (lf 135804653068487)) (lf 17114783959)) (node (node (lf 7748434236364146507923) (lf 17046683694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1144052852273938552) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401054597152) (lf 846759199492243478) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162383)) (node (node (lf 87971266199692) (lf 138550545711156) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161600707) (lf 1022420479841370138) (lf 14161600707) (lf 14161600707)) (node (lf 132506789388457) (lf 7674737335355692335136) (lf 132506789388457) (lf 132506789388457)) (lf 3539279)) (node (node (lf 11879653543) (lf 981886981401952314) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 15235416144) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 12617220156) (lf 1974385) (lf 1974385)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p28766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa640087e90c691bb6376805c9f171e44381c7fb0e0528de26a8a369f130eec2504f878dea1ba27c2c4d309aa28727c1ca8d153213445134f81887a01ea7bfc2c710221cf63fb873c9efb19743f5c7f70fd618d23c9c7ef0f251bfe3fc86fe9ef71e0437ac7fb0de93de61ae82ea9eef05347bac0df00f5211e19b81cd108d3dce070807a9ee3029c125494b867a0ce44a54f6f80ba06ec7b6c71f0dd11bb637681050fb21c1a7b5c4a11d87017476187949ed31e4c3f787829ecf09c403d47218fde1c827b2ce4f06d13d8e0a7807a88cf04b409d84669ec30c7c7a884be9ebf11541bf83a49ebb0bcc17580f5028204827adc1f103713d6679f84cd0b7e117422d821f1eaf086c0164f5581c2069c03b84469cbb0d1c72e4f5385220a3c77d4f518e9a1d7c3d24f4f8d3e19f42fe86d08f571a6c789479b8f561e6a7a6c21903713d2e06f81a68f131fdc3c4477d8f6a1df27a4c0e300f5202e3af874c8f8b1cfc3a1c7e30f891b0640587430d2e1b04316831a9e8f3a1c3fe4ed78d363b5a748c69b02b2394418e859f1d213d1622684b69e871a6c0ac84ba9e8320043d64777901a1dda2a2c5130a893cfe2da864909993bce1ce85408f671ecc7794f3d81aa02d279dc55b0c093ce610583169dfb0f4403d4e4b8d4639241988e4b051e0a4477e4f379d860172724c6a30b7a08841118e489e6b08242c44f33815e32ba3e7c7cf10021de2798c44d08cd3cbe2a585869e5b174c30a47d38fa61682795c5fb0d9d3ca608a8d1a9e4f19fc3674f258d2a19cc36146df8dbe1ffa791c4210c0d3c862ea843708193b9634c83dd0b9a3b92372c6990f661b947794f1d8bc23c7278fc21d068e3c76054824a8dcb1e6c35f86e50c421ff43554f1b901a1e6a779c699097612e42cc8ef28d8b1a5c3624f19834213f278bc5f30d893c563ff88010ead3c4e33a86c28f671a54405880f0dca1b7c3fe879d1e251b8637087b29e2712ec25c85930c4a1aaa255c0f50249129e253807709553c46765872a891f1e6c37287db0c0d1226247864309113c3e3998f0d8d2e19c42f686c09e17080c0fe85349e13145c28d81de9cb3396435f47cd8dca1f342d04f078b421ff440687cc8f471b843d14f058b9a1354781c6971e021aac73cc7fd0dca1e6c4058e789e030f7c2f986970c42189435f8445096d3bfe400879c9dfb0fac77e4165812a059477ec3e900593bee1f383e300591116222879c9df302541c080fd00593bde1a485df048d3bd63e188109de718ac35f4ef18a32146c0164eef8ce61afa3bac8050fc61dd22eec5dd0d753bb63028eeb8ffe20043ee4ee99c9a1f6a773c5e11a9d3b9640786df0f3a202c37287fd09aa1aac31284b69dc7179c35f4ee18a2a176c6a74edf81520922399cecb10151b8e37187328f871fdc3e14edd842a096a188c3110b4115161ce85449db7036c1394ed98152093276bc27b0635094e2ca859f0c0e094c20b4ed58b3e105a769c21504f60c8a768c143023d16be2d885af098d1afe34b86be9d9f0854134825a9d9b1e6c765c80d0ff91cbe3f1872e8d8f1a5c10a82610d8e3b2639787e310253b1e05c80b7004201bc0904ec581da043a0eec04d03b93b0e3ec86ec9d830a3432780f905d93afe1bb83a69d7b01342a481de857b00f40fe81ab039d0ace159863f05793aee02681ff03b93ae622a84c881e303cc078864e9d6f0a0c1954eb5823e1a1c0904eb38c8a19342434eb188d611c43274eaf81fa130c22f4ead8076051c03d4eab8a960f2c23f454d8a2e15342df4d83809e3aaa6bfcd4f0b7e1a840b34d7783fe07f41234d759aea0ecc1d88d769aeb35fc1dc8d749afb3ab46c183b11af93ab61db83bd1ae93aae1be83a49d53391c1d583c5078e101a6a7c6a3043a16fa000c00b00020e226a6cd4d1aaa07a46a74d4d83de07d46a6447f809a11fa753c4c50b7d3a961f285be88ff078401583a888f311fc23c864e9d47013c1e5807a9b3336643008d889d4305a40b682ba9d3f05d40bc82ba8e3f1fec38f4e9b83fa3a6a74ec14b034d3a6e02681ab03c13a6602681ff03c51da63fc87689d2f10cc03d47458e8a200438b4e958d2a1d0c3a586e50dc21ff43d184b9097618942c986b29d2702bc0c94e918c6612f2747c69d0bae197c35b4e8d8d2e19d43634e8b87aa01ea3f3c7fd0dca1d0c3f3831b0b3a18d22c7c58f0b2a18d418d87eb0fee1d1a744c06f09513a1e40687429d0b1a5c13d8675064639bc36047ab901a1eaa222c6df101d10fe21f807308893a0e20f84fc9d030bdc1b54e7f85060aea299c5150a6539f6343864e9cf71a841f284cc9cf31a5c2f983df0d7e18ac25b475d8dc61d7273bc159064539d672687aa832304540c84e73871e00b2738c6971ce139ae34b8e6b0dca1ff473187450dbe203c738c6c30d8a18842c686ac9cc70c743138e629cdf203c736c8010e8939ae34b874310160c7431686c29cd309e418d4e6783423996181836a9cc70c7c2ca86ac9cc30f442c44e5f8d2e1e6c3ce86e50dbe1ff440786ab0b1a1afa72ec21d065d396e144835e9cb31684407831190021f3a187c31100ea0c3a72bc6530b9a1ab272ac4950cda394e32b83030d1d394634c8159063d393e3aa8e4d901a202a725c4cd0c9a0cc2724c4cd08b611740164e4786fa0eb22c1c6810dad16062c080790b05) (ReplayFast.packedGroup 6 0xc72809c08d01713f167e28dcea023073415a500f9d9a1aca806c1170e1a1b72805c08d1e79402604680b4a00f13441ee87d8a00b13447e950038342364a800c4d71fff17343554ffd9d9a1aba7fdc6531ff3173426a8ff11d9a1aaa7fbc0d7016d3fd63bd87a09fe7062c27e4ff1889a13547e9c3dd096d3e7e32f85d70d693e3e0d084fa9eeb08342c24f6187be12da7aec029023d3d6e07a811e9eb30f7425d4f4d8912121c22c811e9e8b137c22a84c69e2712543454ef3842a0c8a76cc20d0b113b2e06a80b69d8f0ddc1d44eaf8db21b72754c0311f3d39de34a8f8e9cd31a847ac4e638d363d82129c5f704a5211e103831281670124059459185e63d722c7c5910b1d203634a8e62900319dc77947fb8672211a363c5f50d8d1fe60278ea88fef1a6c73b47f58a263f4a3f7c69f1d951fb634d8e688fc7082c7ba47e1806a3d323ecc6991e891f5e01a8f5a8fab012c76347d38bc23b623dfc6971e251ee62358eae863f1a6c18f45218a2214822a0c5130a8106ee01a81ba837b00d40de41b9806a06e21c4c03707110e2e01b838a813f00c404f409b8062026a04ec0310139028601880a0822f010c08b41078066041a058c0410161075602281d483af01140eb4109806604221c6c0370719041601981048743011c1d0439f808e0e7a361c6970d85150e28985428ee720043b947b590021ee23c2c80d0f7d1ce640687388e2b203438a400f8fb2003a3b2c7d90ec91c8e3ec87228df31f6437c476d8fb21e123b1c7d90ed91d7e3f787628e0b1fbc38247418ebe1d0238dc75f0e351e363da878c8e331ed438c47d18fc61f4a3e5c7e30fc11eee3fb87f48e6f1fdc39b47a78fee1eea3a9c7530f4d1d9e3a987668f331d4c3cc47878ea61e1a3b8c7530ee11ea63d487ca8e531ea439447258f521c9236dc7fb0db51d863fd87608db31fe436c47278ff21c9a31ac7ed0c6916863eb85a08de31f542d046ef8fa2168202ec6f100b91ba6377805c8dcf1ba402e46dd8dce0172007c6dd001d1b6e36d800e9fdf06d4292474d8e9a1d7c40b86be9fdb056418e86330d2e0c7c2cf862d0b361afc407879d90021e7425f4f178d2e3c5a18dc69b06350c8e34d8322863b1a6c18e43218d360c82355c6950d551ace34a86b28d631a543584e578d2a395a25dc699097512fe34c84be896f1a6425b44b98d3212e225ec6990979148e28885228a4b14442924fcf809e3f3a7e6c0491f990e0e28c83829da3012c7684f9d8d3e3e7279ec0491e793e6628b8f989e3f178478f4fbd8ba63ef27afc04f1ebd39763518e5c9e571a7c7954f278d3e3c9a75ac04b1d693fae0ff8ebc9e1707f40ee4ef78a2a3c2a762c03b1d893afe0278ebe8d3b087477b44ab809612aa2eec69d0bb93fa62f98eee9d731a8475c4eb78d463ada755c2031d55077e02681de83c301340f041e5809a07921d4c04f07510eb602783ac874f013c1d343a5809e0e921d5c04f0755391e0278e468da71a7c36946d18d3e1b4236ac69f0da91b3e34f86ce8daf1a7c36b45838d3e160a0f1c04d03c5132e35084ca89931a8426443338d460cca267c6a1099d131e35084c6899b1a8426646b98d3a1ae20d9c51b036502e602480b88aaf145c2ab412180960482092c04b0249048e0258122816f012405b40b5809202d2087c03b021d047e025811e8a6b145429a45398a2a14e22aac5170aa9154e28b85528aa3145c2a841cf807a073a1c9c03f07250e4601f8390872f00fc1cb4395807e0e52195c6a306550cb6351832c865f1a8c19743318d460cc229bc5150a6d14ee28a853a8d771a7435d46b78d3a1ada35ac69d0d693f460248fd09f971a547e54fc98d2a3f22673c03d19cd3cfe3508f3e9e13013478447cf8f9e16827f3c1a11ae53f9624a8ca68db31b640074fe38a0612a27f0c18b18fd02ce059808f012216fa081c05d02061c0c3744fdf9962062c6a542238b6e088c110864f1fbb115c22c802c9fb735b46fc84f91bf93f666b68dd906ce37027ebc02900420fb27eac38107da008422f4fd38bda150a7e8c0d71f993f3e1be83a69f9b024405a4fcb8d321a6c5004ec98bea02bc7468ec904c13f2634c869715cd3f1e1ed841f082d3f166f48d2586ce365a690cc9904aa36ca675c21d068e05ac125438387920f3c1c14ce780c600740e742f3809601341794c6798ce339c0c78d2098db3494675818f18d93f0e28985f10cf23f127a0c2151f851ffe7a087fe9f8b074c2a14fc38bea1b0634a86c09f8319642e486ad8d2a1ab27dfcda119a20a6c6ec4fbd807200fc21b84109f771cf44014fb98a06069a727ce4f06d53ede10a8ed68d5f1a543574e69842a39a2113c2270b7d3ed62fc86169d970d547ce46c18d5a3b2c360477b8fc61dea7d9c1a106d53ec6404875d06d13c3e34a8f0f0d593ebe13c829e9f5b1f147d44f93807200f47c94fab85060d0c15d4fa984ee0bdc1624fa78b66186a7d2c72f0e913e8e1df8f868e5720343954fa183d22eea7c3cf8700b93e7e02e8f8701413e4e10e8f929f3b17ec3684f9b807200f430b85b304913e662fc85529f2f37ac6cf851f1bbd3e5674387549f270d1c1264f918342365a3dec7e30f791bae3f786eb00b93db602e8f6d03713e3e32c85c90a220ae415b81b5066a148c3568f8d8f761fdc401470d8ff21c327bac14b1ee9)) (q (ReplayFast.packedGroup 6 0x46d67ca8368a3671a7c34091b18502193a8d7c6850c9d3ba62f386690ace3ba435f5027902620443de87bb0a461a340da9026a35b191415a51a1a342204a89ed13d102146ae2b385208f6b1ed43f950e18f7a43828d4c14d234f03840d351a5850e042c15b51a38ab614828d0c7cb0c09467e32d833b0d593fbe1c28feea163176c8584ee99dd2180a8cec2df1da1466e14d81b8a33303e407b864ea32f039c08344118b4616c42054409882216a4204428f850a0a2c1864221851e0884198519587620dcc082918307110c4e0a0820105b20c4a293c03101921b72200c52708020e4a2a3c547074d464e06280310086039c37651918b5616f4206460b8c1e182c2df518f855a043a8b5c3d10ba645aa3b8c5cf0b0d1c4e3b88712a2e70dcc1c44f9182020a6c15c89768ad345cc7c84561808a00d40d4856103aa1c9c38e86dd0ad206ea3b3c3890ece1bf28c5d18b0b11447e03c911ea31b038c224518b80ea12a2881c075220546268c18104a2ff05340d35173a2e613c48bf9087829a421c8c0517fa2fe38d471e84f31c81461e1e583aaa30b168c2d8840ca3071d9c3855181829a12ba8bfc4f122f317fc7aa51738bfe13c47c88f551f2245e413482631e4e16c42d985a322fe06648b99181049602a446a8e330d76135c477518186a623bc719905509ae23528bfd17904d23c9c2d884230852415446a517d9d0e45ee3aa836a9edf18047224561806a15842ad8f6ea2f317fc6e781a11b2e13c48bbc0df04e601d40d34eed8b8a3bb28bac07904e545ce2ff84f10846365c7aa8e34a2e33a0478a916f8b8a196c202c33d0d590ffe2d485bd048d0bc61ff84050b7d0ba6178864505d145b600f807aa2d7149c1c9516981f6193a8b3c0d7016945960738104a2c714b40e751618e4606ea8afc2db05a2193a8aec2e10c9d1bee39286faa2b7441c08251598a5e0e528abc0e90209455624083a4a2a71c0c0825151811e02d2384c7250e1102c603f80b0a29f14ac1ca40d1810e034405a514d8c961904177514b8c5218c48a4c6bf228f39bc18d5145840a073a776ceed0d55450e13b82f7053d450606f8e9c9dfb00fc77e513f9526134c543513d8f761a3289dc65d0caa25f289cc44d151944de337866d138d3e367c68520a26b18b418d513385ae0b4c7cc5131972a2db40c68b32a25f051c15d4bb997de2ee429f8c048f530b5409145758dd21ea42ba512d80e201bc18b512b85aa44a60a08314a24f2adc32b8980a24b3f742455123842a0972890c0870169447e03b83149d8f0f14763511d8f76204288dc1a90371446601f803908151d1610a8e930e8a0c7a73ace7509f9445e35182891cf90cbe10e832ea22b04fc091511381a602da888c1070e061c3a887c5f50d7d31960c78c64a21b1cdc150510b8ca61aba884c28906aa0cb2883c6f90e0d441613c83370639440e0378272a2030dfc22f50ff8cd21b0a87ec1150cf643da848c15921213dee7bd809ca1f7173435850f981ea048287bc2f721eb09dc16350f3843a0d1c19550f1902a201c36286c30b1a188435550ef82b22032876c115058d43ae0d08190a1230ce484850e98d020d54368480d86722032873c2151ca14396144864ea1c719a485f50db8f4a1e8c405881521b543860da8522a1bf0f5c2c550dd8b3e0c8a86dc6c50d86166c3168322a1b30cec3f650d78bea1b1286ac6610d6d434e14581de8fef08543fb50d18b2a1aca867c6630c9d43360e682baa1970d7c85650c986863ada856c34321593a0619e8e80a05f065481790c4a18f081413950c587be17dc20d50c385f61a3a860c0af18e1168637185a0a023198c80850bf8d5642f639986c2a177088c19850b98d06193a85bc0af195e404c6a450b5810e00b2807c3b30741397e2e6900e8f67397c3d950b3827a047a858c1cd0a6942be33c81d31f861f163e282c4a15b0a0c19650ab8bee1f32854c65b0d5d429e3dd868ea14b02bc2fb825ca147098c78f50a1815e17dc7e3509f85821a3a84ec1d10aad426e32990009e6304547985099889a29ea84bc1150cf63cc284ac3df015e17dc20b509384f60c72848ce950639423e0a18122a11b08040f1508b8c6e18fc36885b3065542260a684b1210f01cc0d350858b3e12fa841cecd097542060a58314a0ff01bc224507d85060ada80ec347203908fe11f85bea0f704fc08f5079839a41de2ed853aa0eb164c35550738cc20d4435c507182c6392a837c3e520a941b60b18e7aa0d71eec3a35069843a0caa833c2830c9d41962f080a90821418e2e486590d55418604780b8a0bf087475b505d8386091a82dc3e5098d41661bd8390a0af19f42fe86cea0ab1784054840ca0a7397c25b85930b321aac39986bea0a31e8c40a86c2a09f0684826c49509f5412e355858d0d7d41261cc8550a08f37842328cfaa08b1ccc35650438ffa3934362504184f20cec81e503f86ee0e9281ec6ad1e8e0c7281dc303207302bc64150378bfa19f41e483d70aa140d62fe867d0aae1544101858aa067069428750318312342a817c39902221232816c20303b940ae1c4876700b940a63c287f0a04f0bd415a50258dbe1fca811c141023d408632a855d0d19407e141901d843a0cc280dc20f0b1140661a183308f1b0f7c22687c10f8e3bfc3be878d097e106c0c78468a02f403c25d501584f2) (ReplayFast.packedGroup 6 0x46be01381dd03be0a348d75153893a454c3c84485890a126a94bc54b03c14a561e383a4a527053c18a5291829e49b2947c3d107294a3606980b4a517053c944c3d709594a1e1e583a4a19f0a04867528586ee0f141c844a9879e12a2929c0c924a54a0e1fb809ca50303241fb927f8102027293ec20f00f549ee0a680d3034d0c36100830ca4f34664090527785be0b94327527587920e92939c0ed024149c616b82cd0c9d49be34086d2a4db083c18b526b87a6141c25752698026006c03d4293835a0a4a00cc011003201ea933c2af054a193a932c3f90139498e0378073096122561e9889487270de41c95261808e0dcc815525f854a073a158c10f054e0ac4327525d8262455a92dc47324a149661e9814308e612a28acc3d122b1495e1718eba8ddb00cc3765255806604d41df86eca4a70fcc04e52078baa481a928c14321f13dee01c80d900f51d861dc80c307e601fc7bd842e873f0ec41b9839f07121d843b5524f866e1fb2926c6530d59492e33a82f71eca1afa7c2c37b072d3e0e7c28f831506135c50d4f859f0a3e0a37dc0e92329027e04f86fb2235492629682bca48f050c2398120a48b01141db853f0dd2075e39481d6a48700ac013839500ee043a920c0e91f1704d40828f8b093548fe23d80f9024148f607a8ed0a477009405a4e8980e63a220dec1e9035206f291cc20f040e14d291bc447088248d62e9840ea07f0f1481f4e8b81c63a2a5a9c03707763cda5a5cb4b0a7e2d4a5e5c46516e92e9602f827296a32d445d28bcb053a2d3a919cb47026a2e5a918c5df0c761ad2917c55f153948b61f980c90141222e28a8517112e221c2ae888aa4570a640998106a4530f4c2584a418ab629027d0c55d154d2ebe90d8fa1175d489e14e911aa44b04e40988b56a44700f401c824ca443020404d521f8a2a146c8a24b33819e0304599521d853a25da5d3c2c112712d465d38b51052e2d225d3c29905362e9a897c30f225e0c5290dc1f503de2e8a7b6c1a91ed9486606280cd162d485e53c8a7ca42b03541394aeb855a2baa901c3c92405484e5a984651689484603b8079062d3ba62e18ee895532a842ad8aa89e5f2894510855d143d2bb617d893e95d7145428d8f2e95d32bac574856715d92bae2ae855f15d51cd674387349723147c5c84a798a2a145c53c855d14ed483e32086490a2e14641d3848ca41b3044603868917a9482e28a851b0412073a904c44d0971481e138861aa40b145428c8394a407145c28c846f07513eb633c8fc303a63eb2900c26f041e185a8ffc2c116bd45765d78b5905362f4a894c3cd0729161628a851700ca018c2c24bcd974a147c5e650b1829e01ec105820704913cbe10381ce98072e7c5ea8367178d2dce5f88c0308ca2dca763c1ff03bd3b0e1ea861301c6111a755c3530cbe1ada442c16102ba00b241bc5e70ec719a435f45398cc642c2170c04305c2316a23fcec309350c4e3b1879485c3011463c804719420b8418982d9190620dc23f8ca7110a0f2c29c48858cc6011463c80471942221429c4837808e328441b847f194d20de7628c4d008a31e418982d919060b840228c79106e0a6c63a82bd0a5a14e629c8cb0912b0384220488584063cba2a7c37707290c4e0238ca10626120465744858eca1e52189c04518f2011c6508eab19621214653831300ee01e444a8689062a320a189c485194e011c650804518f23aac658812505c200a41898663072a327444a88850d12147c64182af18e90c4e0228c790626320c29cc689112912160238ca1028611f223fc14308ea11f61e484ac85c311fc638813f008a31e40238ca116862cfc170847d0a9e466408f447d808a31e40238ca116862cfc83d8029004e03dc0f0847d00f20ea2170c47f18e204fc0228c79008e32845a18b3f05c60b9c17082d91d8211f4090447f808a31e40238ca116862cfc29c847d08fe12141718c98890b011c6508b3f0a722d0c0228c790a9e4664092847d88fa12143274539808a31e429c82e103623b1c8948c829d8f0d9c75d8c7e8a7307fc1008c7f06ce320a23fc04518f2011c6508b43167e3b1c64e847f1d363aac63a85391962147c442447f88fe0b8c17382d91d82048223fc07700ea0ea423f837f05ce45728fec20103c147ee75a915d023d3b1609e8ec4a05b155c8168550a3f314ec1048532a3ef10a421188d4a3eb17641c7853aa3e7178412651ab8caa46aa8f8c0db01c6102a8f7c0d320111846308860d0b7d47b61f284caa3d7054c8f4c44d097d429e3df82fb214e20428f3c3550b0547962e4855d204d478e2e88345868a435230fc673089a187a72fcff109aa397a822d0450d7d187e26990528c3b187c2d1861ca13b427416451e18ba610dc30a48018a262002766c13f0241392632684c31c920cca25ececd0979477e3558ecd1ec13fce21183df0bd2171426986ab100a1ff4403877b1e361b8420b8ff3097547762a0868b0732124c243456183ea158236bc4e50dad476e1e383aaa3b3050409151d78f0a1ff28eac8050f96180a8e9c6df0d59392e2618e4aa3a3176c12551cf8ace1a2a8e6c3392079439635190e4a397137c75c51c989be416a8e3c6bf0b360c6a8e2c68d23871eec3ef4faf86063eba8e0c289065546fe2bb85f90c2946f62fd8f26a377447435f51b989c21b3a8dbcecd0971))) (q (q (ReplayFast.packedGroup 6 0xe0422f536b86963a3a759ceb31da212428fcd1f90b1214ca9b4c66b0bca157c2a190290d194d9e204840d007e3bea9b2c02508bd3bde18189409cc33bdc29a8e610a7539ce0e38e72a6c719a43398a7ca6c31f343ed50e18ace19542e191a1106e098c40990e1048d4d7e2ea861a84b7085413d81d3058a096c397873ea35b18dc8d6505d843641729aec26923414d6e64187a918b5023e80980b9011e0cc29accd6d1a664d5e0c58c8aa6ab19649a991c326994d4e2b392b4a6a319d47268e870d7e166c76b534f8b921964291534d8ace428a95ac5eb25694d2e9a288850992132c22e934987d600b29a3c1db03654d1622d83e9098d4d0e1f280a90bc2103a851c66f21453b9e1f28ee6a68300f4035803b00d20c54159533f87ba13548419062a67b44bc15a533b80560dfc9865339838606ca99bc28320394cd621b80a9232210247f787d29d2f10e474b53338b86159c3de87cb23560fc4301533185660ffc122816f09994c9699286aca65f46843348361265516861ef85a121494cb61198186a657159c89ed13d106d46862f385c3106e159c8d05329a1d216cc96c5327867208547e093259e8e3b5a991c55d1f854c8619c86ad0ffa3a1c33a8ed70b36411298fd04526071ff42cd93029aef08742ea8d76a38308748e0531d82b21b14361859b0b3218ac7314f3b84d23cea98dc5f10ab64ad20c9c5f5015e064c35f51c988aa47228a2c5e123e64514125501787ba135480b51c5a38a18127c0c43b1f0143668cf8f4721b14c662ad8fc2a45f159c917530b85f219bc34650bb8d4642ea982c5b9261545b601f916c890b0eec2425153826a454a930c3b124c1027e0f4809ea48b07bc92242b1828e0ac25d2c0631749429e33490a684471a8c11152cd866e4c128fac34d23e94ad62e292cca35f3c248d751938cd24ad28c5c12b2325452e1eb918a8b2f165c8a5530d8bfa4c3298bc5e71d194c1e2e8930687130f0c1c44f7380963dca867c515219d3af61018ebca44f07a491352018baa480298ac131020945ce1da9172a62704bc8cb519b83e6466a810c66b20414c461e784aca5cf0824973440187aa10022a3c3cb0a8d458e1049162a4d70534935525f840e497a939c13d24e549662809258a52f080c94b48958a0e225288dc1e9223546ae2e191aaa31f051c8c748018bde20028cec0f7233946fe2e791bea2ab0f1c8aa514f87a2453a058c0bd01611ea60a087a88feb19c43fa4ed38d363b4a3dcc37b0f711fbe34087ee85c30104170454f878a153a83cc66320f14c3e1e38fce9e1706ac7854ebf878a3afa986c67d20594c2e8b4809502cd4c2619b8269260932060c68c80a6030cf41348fb122dd4b661aa91c09ea70a1c96c4eab9df63d4c0ad8330864317041908a950b8617145488eab1531428e17d868c9f5f195c7d74321a1460c8498550a38b822a442e4930715310c8619089eb068e087435185c1110221fc28a90a3153617ec2df8e8f1532173450e87d31ea6071480e815b1df5428e19089eb068e428c7478a98a147163419089eb152e19a435f88170eba0c0c2e6833d143a428c1b452db8e5e4292190d2db06a62a642e68a1d0b922a4498489750cb609e419b85c1110221fc54b830326022a6c34f85fb1eae2a0c0ac82790b26165419087470e961cdc3dd87a3054212fc315844d08a61a3434783c31f153d5e054851507ca39a420785bf02ba05841c78f56a60b46d492752db8b824c244ba930515364c1c54c85cd143a02a42fd8337152e0c0c6ec9201062e051c96d530b92ea4c26984907315314c261a6888110fe17242e68a9123ea2872983c3530d754c1613c833726014c0e743831aa3eb198c0e687d323ea087c10d802d050e042c15d50d5869e4352980d2fd0cd22a5a97fd2850aa14bf62c6859522914bee05785f70d7e204c397877b25f309842cf841aa5ef0f5c2584f6384163d8a97ac3d50c2608342c552f385a63aea96ac4f325a94bc61e984ac8e6b0cdc39a43138626126a977c043025e1baa976c1a903754bae06b9008a5d3082c8818314a5cf14bc0e7516d886e10f48b68390a5cb03a409a8104a5c7175430c438982761a242504007806e1d7c375800707114b861f78440a06b40d42c052df8b4616cc1234e8b841a3a2a96ec095012616fa96dc14b030d11260708448a5b30a1401652d781ae110239ac279249e1cd415043fb8b9a0f7426a83fa9ee704fc7b952d587720fc4242c48507114b4e33f8f9ca0cf1a8c8335025867a0c0c7e0902520414b4680e8d4f259f057c0ad8ef0a59b09a430252cb878e0e9a964c5eb04b94b1e40b86c4a58b132c266845509d94b0e09f92c30242117426352bd838a06ca0c9d2bd0325468e2e191a2a58704fc960d23f21f2133295fc45509ca131a95ec71910294aee21180af19454ae62e9820d0c263bf420352b78b8a467a95ac65320893a1610a8e84a2cb04a48b252b389020482958c14105aa047a24fcf370f2a127a957c6f524fd4ab601483a4a557147c53b52a98d120a6c4c4516981fa45a2953c3f7254701fc95152a580ea01c40d352a3817a0272116c22d0b7d4a861e4807aa53f14140d3529d879a100c1c8529b8bfe10fa7f1c3c9029a11bc7f1529987de0e427c3c08101923e1c929424f87ae4a62122c2450b56093a389c1170e260e8294cc14d1ef5) (ReplayFast.packedGroup 6 0x523e0a4817ea91317d4a44532184f64c82a46c235029e142aa45c5a90b62185a11ac50b25e21432112c225046a16faa44c5f311dd521e0779370a90b10dc2864e858bea3a12a41c0a507ce1032a40c5d91df6520401651d1843a4742a40c38f080d51fe05790c4a1eb0be487a547da5fa411285cc517217151b6a3686b4a8e717e434185770aa151562fc94550aee1a0c75d8f988037006ca39547b8baa185aa3cc5f928a94e562ac81d127294e4e2fe867d272551de10d92e6a233174c88c54758b8a1aaaa39c061021d51c61058eaca71315dc2fc85cf205a4e247cc546f807e00e420753899e164e22886d10d100542e622a90b8a8db18f42635201840e4b7c900546b83a61d1c39e82c4a8d3174432f827ea1a339b436f90d1063551562e79454a8cf0f54220546582a639eaa31c21528a5518610181e2a8bf157c2a04eef888a3bbaa2ed0292041516e28b8581182145262fa82152291516622a9116a8af1e84131877b0c36107484a54558aee185aa29c5f707b61f329f6c3df27d951462d9824aa89f17d48c9544d8c9a4eec1f484cea6934d149a484c6a38f393474391c6a89705841f584ce8feb15743fa53bf8baa092a289c513277d4c7e13c92fd263e467a577c181030e02240b34a35946a29a42108aee933326644aa53bb85164eeaa24d4230b624afaa23cdfd1c0a1a246ec54458b7a0fa41f59223005926664cc842112cd510e33f864ea84f0d5ca1342a98552193aa20c5bd09994bfe334910e8e3b00f401d82ba8daf19fc36b46d98bea411213fc5f904fd14ce1878dd484ff15dc97f8532837309fc13e86d90e3a06e2a1fc30f1bcd50f62e886baa87717cc35f46358d2e18d2990d2fd264150e63fe8e4d106d50de3428f98a86b058c80e54339b1e344c0c48d42a863063c653542f87ca4b122cec7470b3918d62cb86350fd6202c2cec811238d165e2ce8596a85b122c2448457074d50ae6c98de706ce3732a14c3e5257d509e33f84e50da545d60399174a84b363c653818d1a25508e2728f26a8431a04368541f815e322a724cff719150bce340828923ce0d541798e48a23301b401f803900ce48dc88c5383a7064292a0ec3df2745506e1a68283043a4b443e981c31d5548e691c912e8e731ce43aa4735874640b2080c3030e6a0404a075419a2d24b740b35417a73a103aa0ac263036a09129d7d2f707ae4ebaa09c281021a0c2c15b54118bfa154267fc26919fd503e19b830322fa493aa05c269281550361819308a81717ac303453b807e00f429d540983420dba576c30315d9430e33790c2a80f0254a02cfd702cd123e13485eb091d500e21b906ea80310dc2e993ff87ca103208ec11d08b203fa9fec5770a714e461af90f28fcf10349c8840e8b1f0ce434a827b0cf6163c3f386aca7ef06d410885e101524fda9fdcf530c9d4fe62ce863106354fde1318248a0330a0c80c53f587821baa876c67b21d94fce1af937ea0bf0d7c82f53f187b61f429f7c18f19514fb62fb87d0a7d70ce42e286ad27d320243ae87fd1d0e201439793b8a7cf01340278556a7cb16f412453d3a7a6209a9dcc2690bd64f1c9dc91229def179477b53e38d5a3a443fe53c585f619bc13d9093278a0daa9f0c355057e4f8257ec4e115f94f861a391c1136d2bf61a38afc87fb17341ee83fca7bf058c99b53dd82a64cda9edc33520e14f661a390708a8717942af866b0a854f5e1a19070a7ab0d549bf536f870a4dba9e9c5db0a6d4f46144835521e54f3e0b191ca95fb058c57e410781d2041a9e6c55f0cd61a329e5c55f25694f261819300a78f085418f5191869a02a48c88f1ca78b062416353c38616043408d8150a783115432753bf8bde1f32748cf1b1d0e3a429dec34d0cc641e429c81cd219a404491c83d1048a029c75653bb851a00b29dcc18b06d915563428554a76f17a49d653b58cda1a327d7c3371f5d4ece1ca8408a76301dc9d7c0750b154eb62108602a7570bd417551f381524e7c8f951b5842a09a48da831aa753156429c5339850a4ce23cfc5fd0cfa154a191c69b0f3e1e943f5880b0b3a0c8a9d3c3cf07214e96477826914d94e8e0ac8e628f1b0e743c68800a74313849a5539f869a068c0869380a3e717842d9918523e6488c0e48e96a673086c99c539d8b5216f4126539b86f64e3a9b2d36502cd4e6601e803904894e5e0b380ef030d4e562fe8552a72707442a950cfa0f214e4867837b27194e462198394a71f41e429c938d87a20e429c5c02902cd433633190cc9d4b174c7525389a50a14da9c3c6831f31396e72e8e5b203929ce0578a72a70b05bc12653839dfe1cb26b0c1c3049934060b782ad048933e61b28c8893a303d4958437986f20fb2468c9d104d22342644cd01031a3222640cd61190233e29c0c0a9030d4dfe1a0905e9e4717a4791536985f6074c9b4537d80e201bc18a4ef78abe18124d0cef713420bdc4e94ef785f63bda57ec4c9099619342de83308a6b198c29a4af595fa2bd42ae8af8a6f7159c57d4101820206640c35379a562047c08682b6a6ef168c9bac5b1080d39ce1bc83969ad30f3c1ca4cff8bd61812643cc871ad2063467f45358bb214cc7398534a6e70d7c196405d80ba1e1c21653718292043a1d1c04f074600b29b7c41d08111e163c287daa6db050c09051f9a50a14cc1e591f88703)) (q (ReplayFast.packedGroup 6 0xd0ca7e488791f6294c211940a855f198c55094e90cc6194431b88f7149a26cc33782fb153e2a9415789ed04f6516c19c946b0e761fcc54e82c5272a428a157c663266e0abc0b18a84855f198c99b815329d25404a818a1f0bc22a7c552937f0682087452689b305f6221c44187d328360abc3668de8aa0753a4328908387ba420c7ff55018682221c44184d509a6287ca7e8a90953f198c52689b30c7e1af4348939113d929363318a4d13da540433188f70bea19a4a818a85149a27b454f8887110653a4328904529521afc19a8a91101e1b7c35584d529fa287aa81c663149a53c44f65501a7aa2a9296dd2db1009293654f866311ee53a43288a4d154a53ce19c8f40949b53cc3318a4d02b22a12526d4f302a6198c47b94e90c7a39ec50f8a4d0ef21b7c19c8e56949b13242708a4d21422a42a79c66329d223dc54f94bf86724f1c7a3924c953f198ca7485cd143e171454f85c111ee194431e95010ffa53cc4f683390d5e540c54880a9297d540e19c84d303422a14a328745149953ce33194e90b9a287c2e088f7110e220c9ea8341266e2a940a98669149a064c0d094f315215406726950113da4f5497f8aa4aa033a1c2e68a1f0b2a0ce49e394651ca22a12a7fd45b06721d5c7d954fd8bc253caa7dc3cb0412162aa7cc7a50f46202c40390eea9ef0ce435754f586ba383aa79d1f3283553c631f9434a9df0d8430254ed815253ae2f094bea98f17ec8dc45af8c7a18dc27085af23711ec6a6387b0a9d3198c3308aa2a45f19a489e4fa1953e3e845574aa9a45e2aa2a73cab1156a159c55154e5889a056425f45a18cc619845588a8d154617a434c85110b8623f413485a10422085486489f495ef157c2ad8af6a9c70f241d44e8383423a0aa0ac2691e45401620e906e8c1317142b3934f282a1822772c4d11dca43c436187a30c564012a70c65b1fe5537e32c86ab0ffe13f27b8c5d51ee153768839164a9b702340b354d9886e1022a6bc0af04d232bc7658dcea4fb0f5493e54d5995e063468d54cf8606195c34654bd8dbe418a35ac5d10d694c9e2699062a24f09a41b64fb7835e07727b6c1e91ed934be17d8fb29993054c80c43598ba652f2165cfb70ca60afc18c83590d2209ec33782fb0672516c861873b0eae1fcc16582c7058a0dac1b490a30256032c0f58559078646d46649127061d33266e98cc902e2062469751278a72449a8dac0e70dd9449e47f932715493ede7db8691299e449a7dbc2fb0d2209ec3378ab911fe53548da8fb728d62acc3a38e87155a17443dd87550bf2428c1b4855904c6185aa6ac69115720cdc8398980a9a74fb452b545b8672516aa68c3dd0fa1533e34890731571430e32990c30fe6516e73686df1dae1654356520184de480288cc51528b53a963508ea49f7b3ef488c54cd8d4242e29a3c28b268d406e1eb901aa4bf06b492f4f9185ea3e428f2c65923c9409e32a9026a99701c42c547b58aba1ed481054c99216249c1ce88eea98f1dec850546b84f651ac7db546d89c2531435a946d0c6e16c48dc54c589c2168c2d494c3a372530632184c69e4f138c79354118cfa5042a5fc437081a10248c283e3251e4782a5ec4370c354ae62e986152572186aa5dc4e30cfe525a9bac437290a14240d19374a973138482d549786ae1b4a4cec077292d175e2af855d133914ee2eb853aa96f15dc29b54b580de1102a52c5c32387159c8e791c32789525e0378442a78b17a421186028f9f0f6c3e747318efa1cc2990cd6f031a324a8ebd06323ae4c8a98ec0a90489464620e9190a37b138c8de530b842a0c6a791c5c71e45434635790d10ffa1cec3ab8e87278948e624483c728591eae1a986bb8bbe1aea348c6910f5543761e1847e8f6b1ed4a4b50939506125453a4e85866e0a7a348c6910bbe424c35d46918d220ce4990469190221cf4337827b0d2252d2394ce6d1dfe4372348c27b0cde204439e87bb21260bec16382c50222074439482fb0cde0afc44d889f1d0a194432a8aa3039a14e48fa90790bb615649c792850d220dec249848d0c8a48e48d64e8585f6428c2ac853915464d348108ab1270e2aaa394d30b08c23a14394897ea6173a1440887bb0e7a204c3a1866f04f64c7417d82c503a24c2c85185590a722a8c9a694a1270e2ac2985c89f1136203c77f86250caa4014a528aa28e53203c73688110f761cf439b866f04f60be432b930b058e0b1434783c303de04bc24d87970f221c0c8b282a30fee1ca298ec6bd06324c72742ce8510221cf4337827b296b0bec16394b3822a29faa58c33712fd4c7615f835b26393a1654694b11532472c0a98e8511f952c635e8319057e0d6c27882bf05f606846ed8d73295f4df474e531d857e4c72a56c62f200952ae2118606a953134c85f54a7906e20443dd8ee909e6473aa52d1f5144d0b2e02280430595437686e84be91cf17cc47353f18b9a4fc2a51c11518a15286555932311f9527e2d8840ea93b195c98551cf8caa473aa4dc7bb0b395266214894ea6eb12b42e9843707ae0f3c9ba91e0a92f19542e58522a92b0d34462531d861e0bec6ed472983521ca27f6cfed1cde4c72a49c2fb058d52462108a54a64319bc3299320a6a3157c40047298e521c940ea90210375424e19a935104f619bc17d859d0e7a0b1c3aa836b0312424c405881721fd) (ReplayFast.packedGroup 6 0x1c3c157825d059208741a08a331562175499b81531132227434b85110c76289c2e58419155617e46a7816307b22a343e884bf08a2114c47e8213042e1b6c52a876b112128ce41b85e721c2204c2f09333144d106612e86611466205438c88110f76204c3a182af0ca2157420c90a313751fd6131835885931984387825d055e28cc4098811101e20543a1873d0f763bfc38c82c9137623f49ae8ab108322aac2fc86610c764cdc2ea81531a9e0f6425d816315191066330825d055e23f431f86370fea40840e882f505de044499b81530832065a664d0a514a90b26330825d032a2a6433482af0ca218f431b934d214e0bec8518ab1092640842ac8aab1f32074416282c90c660444a59848b09be29547b08a8c953b1984a44470f8e1e2a7256bc211199122461ef80af212a12fc862844d08a2403a387c63f286a0abc328825d1466203c36f8fc1265e20443dd88130f7a0d0c0ca86bd0c7e224438788f51bee292a448c34304ba19a435e82af0ca218fc5449337043a17540ad815f27222244346934f05ea06d49c282b29123175443e887904ba0abc31d86370ab2157454385f91f32353c2a881db06fa00b2387c2af0ca20974519880f0dbe3f0499788130f7a172426a870f068608743e99335007a2244a7e470f855e172412e8a3310261ef440786df0ca23f049978ad7102a1c6433486bd0a224dfc99b88d706be0afc3878ec987be2842387c15310c6217c77f8697062212fc1098217089a114422986db0e1e28440c980af0336045c0cb4ad78be628441a182af0ca24cd4528419584ba19a435e84f1032a2b5c76484d309ae1b0c40786df055e3f0419a863f1dce53c46fb8a489dcf18f4479906d11ad3b26330819509e21af431f88fd113e226c1a1907114aa37de04784eb1e652b5e0ca93370cc2097454e88fd034219a40a9819314a92a7612e8669055e19442e490be94c319a441b911d239d0e8e1cc92fa832b09740ca87bf101e1b7c40987430d2219a415786610ca218f431d89f50b92426c83194a913ae529c4f48e7b13e2054c469932313de17e4752821113ba1efc40a871910221eec33480af1d92064c0cb84f5213d0656519880f0dbe0abc12e81951f82418c269909b10221eec4098669294e29841d1855d14cf0ce44f743a384ba0abc519881310221eec0ca880f0dbe426c7e0906309a619a4a538a610ab213c435e83390c7a18dc42789a313ae27a44f883e51cf6131c2fc8f9902c205742a881db074613b2530c335055e17243de825d0cd2194431e868d269e148417a81b5070a0acc19c89d713d227c42e983e51cf605bc20741959466205438c88110f76204c3e5877b055e198c33089f514c2299c55581950bf22ac4a738a550b864f120cac25d0cd2198431b81950ab2154c2a881d107324bec52a41958bea19844dd825d0cd21944346868b05ea0654363c1d10d8e10660578a54832b198431f86370aae0bbc1cc811114aa02bc20c84f90329299e519881310221eec33089bb0e86097435e82af0c7e18dc3fa902103a20bd47bc4a618cc223f2519d0ff04b9245e19c8fc0912f0f64267425d855e2a742e4825d0ca2225c48b8813101e1ef436f8fc120c60cd4a5e933528d5245e48b8f171bed225e44b8a8a93c71ff47268f02912f278c4f9889711264f5a48bc917156d278e48b89e314662ada521c6c50d86166c89a4a33953a0ce47f68a8a93c723ec54e82af06723f043fe8e87122e172434a85110ca218f410a8f41278e054c73d8a4328a629c248bc2af153a44444f18a6106723f043fe89171d0e278c8888a61055e2a749f18ad70672172434a85110c7a08549e381531cf628cca298a6694c34f8c5458a9d055e278c19c8fc1100e1b843fe8e8704ba17ec31e863b14c23a941089465063d298651284d71d06294a4f1cee713c64f8c9ef8a609dcf4f8c888825d0bf60abc54e863d0c762a2c54b89f31dce135c8368a249dcf06842e494df083e3b9c51253e3a2220abc54e94bd14a60f7c9f189f320c61ff478d93dda7ba12ea9f1ca9d222252f415785c90ca20ce49f15501842a4fb2a74c4b90c664242a5ec4d3152d51ae26a8a24a7b712ac80e51118ca2097454e86370bf646e43318a8b237a4444a768a7d1cbe2892888c3350672225c4498a7d13e63fe4a7e8a2486470c8c25f4f11886e143a47bc1a10325221e07381292221097647b825d055e198455a8aaf1516179c78893db26c6172452988870fb647267268f16910f294c47d8269110e3c8c54b91c914494f6e4f982af0cc22ad42e48893112e19449ed90449e23097455785e7055e198455a833920863f02782c5811c893c0e86b89109bef435c47648f784ba23dc54e82af0b922a5c2698f0314a523de12e82af0cc223dc55a8a5306723c5c3998fc091ef097433089f3156a225c4498a531e0a23dc5124a4d8bce1b1212eca53155e09744f98a9d149a194431e8df71fe641b45454df7949a225c44988f7152d09765578a9d055e17a447d80af042a0ce41348fc11e2209723c6c6770f192a763308ab4949b198455a8ab7144a29345458aaf144a294c2108893112e18f454e84d7152e13849eb934b098e27cc2d485bd06720d340e182471bee4e568ba8a9f81c6110a54ec3db155e10842f482af11f602bc20b94bd0ef12936157933f02a6056499b89f291ef)))) (q (q (q (ReplayFast.packedGroup 6 0x135443e454f8b4212e41a1819504ba18dc2fd91bd0da21b3c3f793410a9e1ebc479882511e23fec43ed4fd14c1153e1a18a4910da153ca7e8a108f5f065431b84b9237a1fbc33185fb0da209742d087af135e26b47fd94ed14c11ebe0ca8637097246f431f83430bf61b44047825d05f61ebc43cc0af022a4d6a3d7c2af032a168431b84b9237a17ec33186d114ea4cdca768153267e29822d0c4b90686065412e86610c7e18dc47e85a10bf646f436887ef1376295404782fb2966228a2d0c2af0cc22ac42e1866329ce065447e825d0ca233fc3ef87bb269a26ec1aa85a114a912e6331866109721ebc55894e7032a198447e85eb055e170c12e865127aa26ec337826905f647123d7c7af0972065412e82af0a2219442e493d510f223e454a84d320c620143fe8f1b1412294243cc84920c6134c47a9355136121262b3880510061f2c3dd92b5269a23223d7c4b9032a0974157866111e62a24546935527aa26ba25cc195055e19842fd84b9151a21f443c88f315061754a0d8f831436418c402877b2142292225cc1950bf6198425c8f830ba61ebc269888110fe506a3d7c66109723e0c2e981950bf6226c44f941a897306541a1825d0cc2212454c84b915ae29fa25cc1a10cda44e424a904d0f5e1eb43c48eff1e6212e44dd815322112b5e0ca866115ae4f544dd4ad7832a198431b889f113617ec12e82af0c7618e415f82fb15ae175499b8d4f25ba506c0ad83ed00561cd256bcaab28ba528252bd063100e1b848274a098d320f7c9f68ad70975212615790630ffa3c6c4248a4b07be4f72424c19527aa06542fd8343055e4d0442482af04ba418c404875d100e1b8440187bb0ca20bec85185590342502427e8263083a1872424c8490baa4cdca0d8153267e269a451c0af26b5153e2718ffb148d06560ca8a0914520abc3308ab90b921a542a785110ca218f41a688a3100a1ef49a78521036a0e143e9934311fe0844a698a8e91470d3445188a120c63f0419c89f7059253f454784d31535282615781950cc22ae42e485111bee1ff478d8a5707b623fc49589f708322a3c26a8a089bef06543308ab904ba194431f8fff1cae135419c8df7151d3ba63fe8fc09dcf19b47894df7a86a27da3ebc5e90fad28ce33585f10a8124ae34d9462912f19ac8ee48918ba610dc1f284068a9f0654157825d1122225c2a7892b0b3e13541ee90630ffa3c6c504c4bb02a6056499b89f6925715745564897855e09742ae8195155a153c2cf82af112217240ca825d0a2218f45478695059227dc52b8339249a1ff4a3188fe8a9f065444b854f151d22762de84068a9f0abc12e81950ab222442a7889d0aba2ab42fc85d323c2185454d841d09a628cc27e489d855e09742b381951565153e2a7819503422a6a2a7c2af04ba159c0ca8ab3113a156433186370bf210dc2a8854f20c92276157825d0aba06545564897855e09742ae8195155a18f473d8153032a097415785670c6e156444b85510bf224ac44885c90c7a41b4a5f8a08912f198c2a79342912306543308ab88b3f0654514831f912228742fe8637063e46e450d431f8b3e0c7c3fe459f913a275c15789171bed0c7e44e89d7055e37dc2e486511d0e3c6c0ac831f0b3e12fc31991cc863f056419c831e912337dc44e82af0cc213c44eb88971f06286c83181590ffa3c6c4484897913a275c12e8df7055e17242fe8651112e286433684951422470c51181a10672493436f87570f5a1fcc1b684ff0d16098c20e855925c5225e31e889d13ae0abc6fb85c904ba14442728a110f9b1a5419c924d0ffa235ca5f82150bee054c44b87cc9bef19845134a9d815e444c653489d8cc2289c0ca8661113a28a420c8f831e9e29861aa834304ba0abc31f88d7134e4d5451191bd14324f6c08a808f142202bc62d489d913a0654514489d913a4f7c50d4a338ffe418a44ec5fd04ba0abc31d889d06aa235c4d393551446418c3fe85d51a9e4cdc78d83d902a612ea44ed0630ffa3c6c44881532159224676484ba8fc30ce482247d78ace4eb23b5c7cb29dd1c3e71a85071b2d1ba6508909b14951b6ea488a268d8f02a49ce9054883318f416443a38bf24e1c2a881d107450b260b194412031065612e8669055e10640ca83390db5065612e8419055e172416481950cd21af434b85110ca227ac36383350dd227c487f90bf10261ef43bd933513ae27742f993f104221c3c76588d306ba02bc64c470f855e19442e4933513ae27741ed85d504ba18dc12381b5269e14942ac855d07e227bc20a85f920911ba62e488370bce159c409880f0f7a1f2c36f91ab269e180c3029063070a0fc40da841d04c6275c1ff85e1080d1b6e85e8fc08d8f097415785c90cd2194482285f511a5106633082c913ea097444c889d0cd20abc33182950ca2106455894e7106e170c53091a126563ba4409880f02760efc0fb80cf0f7a39b437485230e4a1f841b087d704fa0c6a20cc66104ba0b244fa8669055e23f436188110f76106436d8aab0aba198412e89f50d2226ec33486bd0ca218fc31b86c68db7198412e82c913ea23f420c86690d8620443dd8691137618dc7cc85590cd21af4328863f0d8f0d749d5868c883319a436342c98e1e09740ca86690d86106454e82c888330d04330889f113653f454c42c9901e3bfc409877b0cc2) (ReplayFast.packedGroup 6 0x28ce9a3852d0aa528260c58c968cef0f1c1d445458cee1512495c1550d4216d41f593fa922f08548528fa51ca1238e052840e919314442e48f071f811b0628b85150b0d188636086210c4e451a310c6bf0c421b0244dc5c50d591bc628885cb07b61bc2435c5d121a9219e2ab855306fa4a1a424cc851ace063467e47f5856a1f5e100912e8f9b055415d82b7040e42023d7cd03031a322a2a2c5ef0a891d36226867320a51c56044802c8977414425d46638d424f02330c6330c561d3477946098c6618ac31283390b3f4bf4a3e93030d5915b62ab94fb0aa5144e7a3930a89ff176c9de44b98bf60d5c36b42af85f60aba20cc5f7015e4be21c3cc8319f606346b2431f84c651ea157c5c30ace1eba13ec0451ed9097634d8848832b17ec79641579fee3b2c30d415582aa198c15784b90b92106412e815713d60564a5f88f482af12e4157825d02aa134c83188070dc21ff478d841902ae295c7c781a113ce124c4ee88d30ffa1c54402877b0c7a18dc057902e82af134c0ac94e882ab0abc25c8513063e13fc48b88070dc2198c33081551492286c7c18e8282ab13fc18f825d0972144c40287fd10121ef4743875d032a284419c81a106da0dac17a8305060e238c131831f09720ce4435886704ba0abc2e486510c7a0854a5f8267063605540ab827d069a4cc40da934f0a4a15b41c3419590061eec3fe84ff063e097425c8513055e17240ca85110ca218f4304892b0f9a167c51084e50aba3b9c50c460991ae068430444ff863e097425c8513055e0ce40d08fc1100a201c40487bd0dc21d741b5836d04c613fc344934f036a1ba61a6931c89ff06848c884fe863f097425c8513063e198c20c8195055e18f431d89f113d227742fd81a10c12275c75289dd11a602bc82d906109ca129c7f289e68c13172426b841f29bd166619c90c28a27198c5418663149623d4331841913d60abc25c825d0c7a17dc10a85c90d2a144419c94bf1f82054c40293f11cf628721c3c3871d5d0e7e3f986df122d0c7e25c825d0cc60abc20c86610a261ba45258661055e097420c84b90cc6144c37489dd0ca21984157825d083212e433185130dd2159c2e481950c123e0c831880510061ff43de87430f961eec78d91ab1dce1664301842911ae0c7c510839f1465182633082af04ba106425c86630a261ba430445998b3217ac7a188f28c13159c2f0834d01521f5c83188050f7a1f2c8d5934f0c120e140da841d273a102a3ebc4d314911ba62b385c90dd24f143ef87dd0f4e1b7c8d5934f20c63f041c281b51f060cd405485e1282d1ba62f485670b921a542888a8313d623d41ef87d7042a0c443778a1d0fba1e9c054860326de46aa289c4b904ba0abc2b385c90fea1ba42f48513113620143e588c8913712e448b82ae8a270abc12e84b90cc61fd437487d70ace172434a8195143a235c18f8a21278a085433587db0a2652941ec8495257e28623ebc5c911361f5c47a87dd0dbe426a374c4b904ba0abc2b386630b9228241f78a4b11c61ba421485eb23a92826508825d055e159c33181950ca20f945258a090fbe1eec77392bf148d282612e82af0ace12e42e488e30bd6232680286028feb12e412e82af0cc610640ca865113d6234c9a985670fbe1f743dd86df1dce40044f3942913ad198e15784b90b9210640ca825d0ca218f431b88c90cc61fd4428884f13d252e427094c713ae27c42b387d714121f7c92687a70f760cd49a7934d098e06d44d1934b273a0ffc99c81d91db51fd6331825d0972232415785c9032a144419c924d100a1ff43978a0914c223cc5448215125617ec50d87f52149298631b825d032a12e419c82af0b9249343fe8a091192144431e94b9298e288c49588f8941320143e5866304ba12e446482af0b92065431e93530fae23cca5c88d68cc723241ef825d09720abc2e486950832065428886511412234c2fb866313e2159c9a982690fbe1f7477687a70dbe0c4426a934f249a08444eb81b5066a1f4a331c419055e09740ca84b91192282433191bd13ce3feca7689d694130f7c2e486950a220ce492688050ffa540478d8a0911f246f4a7288f09413144434a85c90672493440295010f961ef41ef85670bd21f5c9a786050fa24fdc46b49ad8bc23b7a464c8c9032a18dc4d68a49298e29424d6c2af0972172412e89ad0672493440287cb26a6238a464c8c911c526b620c89dc919310644ee82af0972172412e8159297d228e82b8f049137144449587db0fad21260ac83df2a021d243d0854e8973198447e841913ea085425c81950c6e2124a6391bd151a29fc0ac913914aa50741ef85a110fb12fc1b293829093198447e841913ea085415786631562539c2e1826919fe1f6c3958cc88f5f09a42f591c48973198452a84b90cc210644fa82af0c7a23f454c869b042a02bc2fb87af144e1f3c82d8a8c8f9f06842d047af8a22172c3e78fc68973198454c841913ea12e45468a55034223f42d0c15907be3a4c38b8eff1cda153e25f86331de512e612e8661153206542728a55094e29fc0d084951b1e2a7447e4419883206549ea834321164d0425c854f0b42097415787af266e054c4248a6110fa2a249aa89ae90fb4cfc1574849868653f45d28f1e8f5f06549ea834321164d042a785a109720974157865111f223cc412884920c6)) (q (ReplayFast.packedGroup 6 0x3dd42058b090cee0c4c24280bd170a02ec28b8ae721aa28ac4e789cd16de2dd45b38b63161d273e5888b8c939b2b9c86a8f75161219dc585920d0a2a145c4e689cf138a47f45e54b118a2e2e5c5ce90b9161f1a244e74b0ba2222b9c86a8f75161219dc28b920d139e27145dc846516e648145984a2b95ce43548618a2b1e952c26320864916161232515cae721aa3dd403b8145241e444433b8b09161e192c28a863b16ea2d145b08b6714563e42587cb0f17760b045e94b0f822a485a584c64b0c760ae428a8517136626d449c91fd22b929e61898485018e03245c280bb0c9618ec5ca8b6d17823c245db8e9d179e2b9c16081a7028a2d5488882b917560a6c49c440b81760c4c8bf840a94570e5c1c2851f17462f341608b6088172e145cf4313890a2e14189840b0a0e14045cd440b81922ffa189c485019219043248313091a44245ff4313890a031c5c2839714f2102c5848a2b06262d7c2828b7316022dc2515c3970a2e2e5c5e185051eea3c245b98c0117720fe45154b09872e0e14583c5b50b4a103a189c4f1018e2e1402a8059072e2c1c5c58b931eea3c241b9846521720c4c1d04b07872e14145b98b011811102e53c848501920e5c1c285b50b4a102c5b68bed17ee11941cb8bf916030fe450c4a798a2e14641d64485960a121458e8b85161202ec2828b1701862c048048a79160d2c3633b8b0b878e483a242c485162a145c28c83ad090a2c545828b8516120e5c1c286410b6a192c2d2863b14f22c1c0b6840f16361adc7c1815d02c237da53cc0bb031e02dc58044859f720e5c1b98b05170a2c2402a8b1d14f22c5c0678b0f1e122c3458591a909e2140c58d8b1907e211942424b0b96062c14325863b029644445888ae716160ae414d8ba6a3532e1490c8b0894f32c745c28b0923522c047dc805500b229e41f78b051606039c8ca839694f314145828b0301ce0e64320864925ae22541ea8b19091a2c7c2328a7922a546a658e8fb9160a2e1458480bb0186030458b8b0f0a0a46a40d38f75163e2c0c325863b00ee052c0a6920f22222c4415c8b1925522c2a8d4c0c3162e2c745c28b090a0a11842328b19029a46a27dccb05170a2c247dc8465163a2c642818b851612051490cc0bb034d3ee61cb837324322c5c58e8b851612051402a80bb072e2c6c96a8fb9163148665c28b0901764862902c04900760e5c1c286410b6a192428292371e7e0f4c9025219828a4a7c58e4b85970a031405f8b011fee48625c2c0bf170a2cfa901c04d21aa3d8c57351fd872e0e145f4853f17452e160438f3d1709442628b851925953dd61ea8f74970b442406891fc96ef303c5bb925b17092ce659892031671441e883927ea5430ecc79b521f876e3cda902c48d09cd47fe10582729dfb083c77e51a1809646827b4c3bf085a3da424d51fd819603145874bb5808e01145da4bd1826e2f428eeca930aba2a425e5cc0517962fca8e7c087011a0612756c20f1d5941962d685150b4a145c2c090650c3541365fe841317e52fae281917e872f2fac826839717d5473637c92a2a36b04a48da50b3827e069a7bac5150a2e184c7ba500f85b242ca1cbc5b520aa145428c839697f730448078bfe97e32fec2098bf0a38704fc87c4715809603d438a51ab8c821924025804f091944fe89f8aaa95d32ba454b50b5809242d28d4c3d3095d2ba628a851715d146860768ef0a32303b492346778a2e146433b47158a36146401c8714a28f0fdc050513d80fe026a89ac0c90dcd447602281ef0dcd4446325863b04620adc90f410381ce040a884c0bf01962cb22adc55d0ab62aba5b5cb6b0312062c5924eeb8c0a3bac44d50d58a2e146c0ff81e0a187430c5c64b6b96be063c5944b6396c62dd429f8b6aa18747fc5c4425b8cf217c412d4b4b96962d6285ccb93171214fc5ce50b38a2e146c8fe4be997d2147c5d450a798222fac28f8bb0a1432b645ce4b918b6e192c5c8509f87ae4192601c5ad0b4a185c30d8c032117083c7a05065841a1b0282dc303259940965188af096bb19ac8124b2796ba2c9c0c68b7a9e1307fc78450518406077a827c5ad0b4a185a7b3c50723512ece01e82051ecd2e8e5d1851f176541361e692049f633ec47e04b91a59e0cc2573c5170a363b1c8a64ad997222e1a51bc4d115cd28c651884d3146d28c656c84d71461238e2da85a511c53cfe28d85191e7d41262d2863b02f21ada817cbb117aa0a6c5ad4f3f910a3cfa807c601178d40165ea8363173d3f961a182b4801304c406286eb1e6e1bdc383809b00124c527e3d2631edb0f4c2234f478d0e0d547984f4187aa1b02799c5ab0b66185a798c4e30da53cb61e98f8109613c4e6c98e3b09f238ca1d3c02b03b60e9a783c4f709ea38ba73ed3bb1cf93c166558d17031a364a776ce351c52104c65747638be61d8a773c5fd0cfa4f9a76fc06100ca12b23b5cedb0ca617142f38669106e44f43b588129db71714a1c924c9d6719d47d44eaf8096013c2484e938c8a3aca6fbc04f08aa1a8432790b90a323bc403683a687c30f8425f4d6788ca346a67ec3651bdd332607690b2992f013c9504c858b7a16aca374ba582c6397256bc14121f1097e0d08e8084b3097c2cd825890fb16841ef821502b221f4a0e4a9d858e202c1b1831c8c4317d43104a61861e376a52bc4d51ffd) (ReplayFast.packedGroup 6 0xff61a9805510690d3e1ee84d11e850c4e18990e70f9e3a1c41987551ccd0c4e41d83030a31075e0e9854482bb20741a7815d03ae213c42241d780ce01ac4178273103a00f434e415d869e019c035882f04e620744118621007a4d740ae869d07f90576411834f26ba20740eb86210d225034189815d10790d3e4178aaf149a2074033806b105e09cc01e834f0d3a215a1a7c82f104620744078e6d249e0d3c42148458cd220bc411803b00722154420827910a6443c19a880f1cda3bcc0a98184903b188441788b1104609a456c8621116601a40359399103a21641a08845062e0c0c6de4ad9905e019c0358272939b055473f488f807600f414b82991985220e01d803d1b3e0a74666485384f24522427c35100a920be411862110a6220c2e8882f24460874427482f90a64e6413188230bea18844418055111e210c334910f10261cbc76e81d10d2220bc0348f390632174435e86b70c6e18fc7bc488f904617d4927888990164b1a441c8b327321754131922300aa0874422905b10b1214e31083531166175419a88230c4200e401e8669103a216410e834104922114887826306063d9240ec669066a208c310914904f20d34422434f80ce01ac1a7881c90430cec58446218c4217142f385ff10a6224c33488212089214e329889290630ce45844821866a019c035881d84e64e62310c88f007600f441881551f5620c401f90790baa20842e688830c42207442985f50cb2411433488568c4320842e6834d007e41e491189cd0422188441348838672213a418c8210b9a208c44194f30baa222419a9223043a0cf441848899106208c2fa88210b9a41143348ae710ad220e32d883490432c2c44788610baa00f401f88210b9220d432d88830a6e2b644498559111219a478688110f760c0c3464821906a00e401e865b161a208440786df0d5a0cd49ce8fbc961b19a44494b0b869a0152584c2150c412bae2e78ad89043443c78b882095cf17547c94ad9807a00fca5b4a7983a63aca521c347273128ae771873328e9273e7438e4d1485273601d803d27320acc13182f51f6126d62f3860491c7010c8da484d87ca48d2425c33d20891dd6021900c8edf0bec1b4471d8a223df2389c5cd202d19de0c78cec80ab01549a0453b84f60ce432990d08a3306846b244859a3e3194672440b826e332a1fec85303ae2162189c84b03ae213215ec68702aa0a0433141d78cbe14ea0aec35100a903fe13c833b28f901560aa82810e3900365c283970c92192c28a863b001a01545af817502d605e45a280ff16d20c4c59280c102ba2d945ba823316c23a7c3b7415d80aa030c0608b6d1eea2d9202bc691128d01560068b85017601540ba8057172a030c8908b2880af2e14006805502ea015c0b78b7b16d614541198397070a05d47ba90a10c9605bc2db817b06622e3c2d2863b0d6e145c7848313221242e408589ef13360cec5794057801a01545c2817502f62e2c06080cf16522e541899109021616dc2d282470c82192c28a851715d60af490582ef218642e44da4055801a2e1402a816b02e6015c5c580c101a22ca202bcb85171e2d1c0068397070a192c28a863b046605745c382bb07fa2ca202ac00d170a192432580ff06261214324864b01fe015c006803900aa02ec2da863b02f2412426681d70186030433b850707a6102c1198f7524063a7c28c818f170514661cb83850a2e44fc7c183ef11c63bc40278b4b009e0e5c073919510722f5c14e8ba88817063c5be41d78c9216d4266839720920c4c02a8b23166e039c0eb8233165a2ccc2838f8307de465459c41d7862605e459780390c96146c28c863b1d3e1dd202bc00d00721924325851b0a3218ec02b823302ba102c07f871302f23a7c0eb8b23165e1dd6595829d1072028c01641d78c96003402b815d08161c4c0bc86490b6a133431d851504663a7c8248397018619dc7ba81d7180a2d5c5d68bd90edf147c90e4677831e2e020ebc00d0a2a08cc1cb8099161219dc7ba81d71692484c9558b5883af0e5c1c2851503ae2fcc5eb8ba917d248720ebc0e708ca075a389cb85090b2dac5bd440b8a2a08cc1cb83850c762e14325816b02e62d1c5c38b29171e0aec1fec29d018625dc5ca8f752141057600680bb0c92192c189900901fd015e324863b001a02645c2864b0b4a015c5c58b97168e030406780e716522e54884831316122e4c07f815d08ca05cc35b81d680af00342da86490c9605ac82484cd01fe0c4c02b83fd166a119420543fd88c2030c0608bc1178619dc2328bbe80af01641fe840b018603045e08b0900ad102e5968b31161a2cca1fec649001a026402c86410732123402b80c11646039c59a80cf03ad0c4e01c851b0a3242d20ebc05500b20e5c28a919514ee3e2c8a98a7f14ea13442e586550d561dd41fe405797862d345e280e71f1629fc2698a74801b1214063840b14f22c2433b800d177e2d945e18465072e0e142da85a5081e2c045e2400d94f2102c58486770626121405e8b8501760e5c1c285150a2e3dd44e6800d057e435474e8b5f16522e5c5ce90b9172611945648ad9201208c4575817c801b3c244e68a791eea102c584867706262e1402a805900ae02ec1cb89cf1d3a2e5c5c490b917260dcc23283a10e261dbc00681d6939f27341898b8501763a745af49cd94f2))) (q (q (ReplayFast.packedGroup 6 0xf54221422583563fac02683d10a5e0894588839293ab4664766482784f20cdc32d88268fdb0cdc3f64677831619da0d8c1b103c124560888c6d0312063463040d581aa01ea101c04d040601ea474c915084223a201dc03b13b2108c4ea4be99a5a34fc3008d4a97b319d416246a78b26189435384b697af19a4a674bd38ca653da5e7d17d22092f3668791151b112f1605c80b7004601c40ee453d8a7a074c8468c79202602e405b8d2b004201bc069811f1aae06246794bc3889a21f25e0c35524dd0c6e13c8337063524ae1f4892a8fff13f43ff86b08fd309dc34c844d022a1fa439d90f6977f19543d387bb0a461a340da82f5056929c60578a70977701dc83f4aa1a2762a825dcc21b25792ede1bd8394975b082c103824497572e6c15a828503b92ea6073922a974f00c40638f369747032493f4b9d9c9e1efa414c33b10511d9e92983f30ecd2e6e14082b4972b081415a4b938c660c725c8c5f511d912f61ee8a5709aa12f25c7c9fb15aa242ca06898a97174c2c313889a97070ce45c14b89821a0ae23f6c36d1f2a1fb25c3c341266e087414190cd0bb607349c24b838b8a4fa43584b818d3253425bec43d20652c2e1a18b0a96f710f4138861c96e7489c14e87230e0e22c2004c00923412dc60048b9096df002479f4b6d80123cb2495c00912552d9e0048c9696cb002473e4b63801253f239ac0090e692d86004948096bf00249a44b5980125132179c00905e52d5e00493d896ab0024a0d4b4d80124e8229ac0090a692d2e0048e96969300249a54b4780123e025a2c0091ee52ce60048eaa966f00248fa4b3580123d4a599c0091ec52cc60048f56965f00249684b2d801241c2442c00911092cae0048e8a965300248584b258012392a591c00921752c760049124963700247ee42238012088a58cc0091df12c5e0048f768fc700243f14b15801239a20b2c00902c92c460048efa961f0024751402d801200b203dc00900f52b9e0e98ae6961b17ec1af4095812a0fb2585c00917222282575c69f28852b9e2a28ef51fd12b66821889a949b17f40ef4a4380120f4c7a441b9806a06e2415c047105518860a5862091931a5446449df8c9a3a4a13ec03504f921a6337949290cf1a64a8045c38b8621a23c6c5b110cd19862fa86608bdf17bc3c6483b8caa20ea459c1551d4122c6094919688a30a0c02a43e18cfe3cc2146c45107c10476146811c915b0554a0948a782aa41f2450c15520cd224e0aa91a4911f05548d942b582aa0ad215dc15505750ade0aa82b68ccb0554332488382aa458a31cc6390c7618f431b82b090ff05548f2487382aa409a0dcc279037121c60aa937890d3179479d486182aa39da42cc1551d3d215e13c8e8490ab1a549f8484f8b525112422c69927d909fe2e7827e90870d346804841869a47ca41ec655265d20ee334932a906b16d49824833887645b2009c03724c1001e00483d7041a3dda001c3f3000e1bdc04e80030016004a417c155249120b616c90229057033495048298dbe39b413c919f0b2a0c6a413c6730b3d208e2268469218a1dec3c5481d9a2e063c655481b8316315a40cc139026e1a3a3f2c06100be069a34ec4f31b0d1a4e16f864e8573055415c4621a25a069a2c3c2d5061d14860a0923f22be047c09184832331147e3be87e48a33103c20683cd01ae111a20ac57b1f690ff6004927c87cf30dc624868918850e2e1b983b107150c4e181810885db052498842e980e601c42c441b785d2434c176415d834239d4526406d8ca62a2a035c6530cb625f2034c3b907823852033c7bb0e7a19bc17c949d058a15649c9405582aa3f9201fcd7306ce376a01ec155050e0aea01dc4290842277a01cc0091d2e4152017cec705dd005e01283e7290644a420740158af21852009c03707e60ee481540118b4616cc126400996160044430806700d600241398039007a17846428248802321a40048011105610842f48055105a17341ed806700da0fbc2218013002e005401e806b007600bc402877b0f96105430183990ab20574a0881df105214fc6cd403b807e005c01e8da50076335414d80691bb900be2e6865b0d5a1aac1fc802e82bb00f401f85590a3e4f4a008c0110012015445885cd002e436442a8067001201ac1398a428023019c036800907de110c00880b5007a10840ae80af18e50576004815d00ce00ec035827304d233120aec0170012019c035829b00d209cc1348db880d301a40358316805f00ec01c803d18420a7461840178012210440d826900ce01ac1398011016a20cc0578c7e801320d4004801382ba2282004c06b00d20c5c1898893067a196c035806d0606004c28e85c91f82201440187bd0e6e1eec00b85590b0e1a349a785210d2618b433681b707760a847e088090eba00e40178c3720ae0dac8c5800919f6011c40c84811bc1005e0098303007a00fc7cb40138606019c00883fd237a004c41380b5207221c2009c0690026005c0368aeb095a0ea46f28121208e21ca1fec87f060601a403381a70a310c4e02a88b3060620b42ea8ae710b20c4c7cd826325990c4e02a88b300d601a418b882d15ce216419b924f0e8e15641fe8313114d0ff63dd865706064ed2189c055105a17ec0348067237a508c45681a7062501561fe806b06a601540348317007600f47df888f1105) (ReplayFast.packedGroup 6 0x3b7c73e8e85274e40245bb83d720ca437c695928b024e09cc0c38e67045630ac60b8c3d1aea0e1c1b38db89aeb35946178d7518423aa25bbc4a718923d0c2708e6724b617fc2578f351d0a402428186cd030e02540a9869f1e762ddc1134f35894e3cd46244f43894e140c6248187064a3cd679a8f3f9d0a402279ac5031e6a3122728c6cb1ca13cee6808d191b7218046cd4f35a4b615aa6d2cda5070d2dde59f8b77031a2e7a798c3250ad53cb605f80c51835243626b84d11225236e48c890d09aa236a77dc4c326c93bc699d845e982b032406780c31829366e6cd8d889893312425385030a023bc49398149095a0f3c69484089df30dec22f4ef5a6221022779d27309093bc662480a9094e140c0bf4eeb87ca139a65dc129026633ea5b5cb6b04d60d9c61b8ddf199a34c25b5ccbb1b512c9e5b58b269dcf17841254d0f9a3a33dc3008d0e9dc718047094edd815205fa755c5a3293d3a8e1608dda9d4317fc5264e9f86c6379a749c6cd0b7d34fe6518d3f031e343a40ec81d1a8d36961b187ae99d333a46d24d4b9a022fa40c48d4b0ebe180468e4c498bfe3124749814922ea12b2671ce971ae5312674981492512129c28185ff095e338c74280b6988330d4624860118813a5e8188d3a99af335c6634e939d26129c2818c549d2717fc25784a70a063a1473e85ff02fe034467183d71a56050c6364ce39a02338467186011fbd336e2819180895f0f4c2808bbb095d335e66d860119ad3a2e0c58c989cd3286c5088a190bde2882633c1592079317e7198dcd0c02390a629cc6718be062c0c48c529a5303446364ce39fc22fa2636cd2918da318c0c68ce299c334046708be89b3309a49644ce18316328a65dc045059e30d46e28dbd1a5a07b46664c6d8316062462d4915997637223afc75f1a59206e6708915103631b2680cd991ab932b66808cac880f16942da8406913b5044734903f1139221659a82b68a5b0ce44a3422b8a5a08ac0e28885106930ae0218c2a9cfb01e473e4e8580e601bc2564e7f87ae162473ec0750959338648a8ce0949b45d488184ac847306ac52642278472089a06ac20d01a908ee114823b0b7d078617181e09cef44b4447937c9ceb168ca284a398ace157c51c4e69a06e39a211fc3c9075508ae115823e93570bdc4d54e698d3e1e7ca088d830a99337e2f0840c8123024405c4019a4d200640b3424192ba254c2698954845b09041164c778b524f924cdc26911d1175e2ff85d70ace266a62ecc5d152d31560bf823703012bde2e291d518a92bce57b937b15e5315632d889a8083011c022804118ed30a60118cde983f0f5c79a42cf806600dc0188c1e8363080416781b0983b30a460e4c2b808e31524ccc5ff1332108ca4c4c29819630a260ecc29019e031c6154035806600d40188c1c9ccf00949c54e51864e193a576caed152d01a61d9806899bf009c0b3489d8b5622720dbc681036d313e0218c4e98bf317c0c68cde9c97062469c4cf5859a0c3a63ecc7d19e938ae3858e238ea61372005c0370dd61bdc1fc9265001640aa70ed2dd005938660af802c989f01140208c4e9c2b01340ff807a9bef034c8594ddda1f234b26dccd5d18fe063467b475f9aba062467b456b993235cc0c68d0a80070fcc92980030dee15ac3af838c9987032405e8ca288172764205476787721d9a65eccc319793196620913d1945026e916809b00fe3272628cc71185e01fc63240d580920352242c48518a136966ae8dc106c636f26cfcd9f1c6e0edc7114d9f87820ecc71542b3840a082c1594c33911e525a614cc29018a03346194c29985203246ac4c17982e367c609c0c90186304a6cfcc2b017a31a260bc0c5019a02fc60b4d299a5231c40c78cee989719dc6254c7d831a31f26cdcca3031a343a6b1c1a3034a01ea6aac5c50ca63baa632cc2f1982319467745a78b4e16e42064d519f8219647c64ce984c633a26a5cd3f1b1206246874ce99fb20d941b08d649977378c1b38d88996704c46744c4b989632ec0c68cb291d317fc8fb88e911b534ae2c48ee700f50f1602783c500f5349e0f88ea899db01346764c558082315268fc0e7022d346668e818d196134060c68d1899db2cd401681ab057530960c68c2499d304d40948ce8996f04ac09c8cb699ab011c90f44a9829a12a237dc3f10df533361dc8f8699970ee41b987668d273b140aa8692998b36bc0f58dbc998707bc0fd8d50997b35540f68d62992f16fc2629418990b460c1c54c7383f64fd24efc29113bd317655782ff8852108c50a42c785fe0b1c097868e98b30f749d14c5199ba347c0c68c5c890b12140c5818918a11a4e23686928cef31bc33b818918b131be693867718dd3196a6e809a988b04cc3764c4387f22c0408a89a6987b310c6328c4507e230f2632c3f307ee3872630cc7f1a5a063c67b4c439c3231041fc8e32987f31fc2098dc69863306c2098c3e984307cc0fb8d9c980b0ee40014c018d3608542f5936128152fe632990a297ef4df405b4bf382b23c6c74390851ca1225e2af889697db055428b868523610ff60a580e107f91e0628a85db0b7d0aa60aa82a88d3316f42d984e129850c4634c842907ba181c3ee8eff295a0c42000c3f10772032421687830f021d7c37a800124c9276609a8139027632f2297c0d324760e921c9c0e30c26)) (q (ReplayFast.packedGroup 6 0x32b671884f91c7132a62768c7c9913383427a8d728d3b3c1c6c784f31b1113a6274869d1b1913a627a84f71c59100e63984e91f063c7c05481870306100c0af92731e7a162263ecd9709ea38f2637c7a3097d13a66378c7d14fe2ad424a84e91c7931f66378c7309a627a42698a8f067239ac0a9818301523e0a639c4e91c8131be63784e91c0531be54c833913d531762d485b10c35314e1cb838517622ef481790a703792e7617d8b9c85e30bc430d4c4b9c9e443a583c397070a02a45834c498cd209e4a4d8e52986317ec9af4c2b829e3ce260fcd1527de3512607ce291c8a14fc6db490d9852399c07a8e1c91b3243446c84d311c130161eb83d30c3914c61e7853097f70bec181893697eb195c4bf4bc784de09c403d46b18b9a135c20f87fe8d4f1ac435386ae9743196c4ba4b799e0239e43574b5984f219c48a4491589a62a22206c915081928265048d3895d33b2c6364013802617fc8819175096124561f193b28b0b390471a84f71b2d14ae5bc8ba1031a2d0a237cd911a2a063465442a99932342c0c78d3a85270aa414942dd85ba3eda224d44b16b1004e2ff852b00262fec2c28397070a101c0ced231180a3022009c52b072e0e142ff83d3002605e45838448802748c41cb85150a2e17fc5e38c09173e44640fc8b8515d22bcc0ce84d7181e004c2378bf48b1353546cb452b8a5611cc0a1858925ee22722c4c52b028648a2295d08918560f5c1a9852b183e17fc93192f700ea05240a78589189224540bf942b0bfe3e0c35084552892058c8048c5d0ad60e1c181835b17da2662615cc1f1a96498c618452ba11217fc61583d7183e498c97b93af00ea05242c486830a5631260b98d288a5746142d3817f0a5640247984c2b983e30ac9318409079e12c40a4817f1863402479d4c2b82e6352a60fc5ff1f8d30165b78f8295b3032460240a58bce2b6200bc0a5002d2d8e1a68b62982f32246b54c158192451a167d08d059d304e0ff8272881704c42054be9818e02825bbc5c91aa1277e14489de96d704a468f4b55826232da59cc0cd18252cc60f492ec847304fc7a541fd83fa08e21d1c68307452a7e2ed8b3090ff19ac43f40ff8cb603fa39ac6830e6929362f08b54948316f459c4a3d9956364c0c58d469473355c679818d18f128567718e0a8f5f23d447e84d311e51e3682c9285092119de0708446807f00fc6e1442b8192441a01aca390069100e0b184e8859f3c2c0f28285056901a66cb8d490312346a01aca411479000675084a70002052401a806902ea08d2034c4a7006a00040a482350002052425683cf0bfe00d482b8e7f25e2129c11f816924e613c48898c5f18822fa4040806881f303842838f6c81bb279419b896e80033a8406e814325e200d43c680dd211e1a0401a926f17824db407c86cf0b5a30cc00080d120ae00a4a7182d50bfe05e496f8c1f19ae3bb471a82cf1ba237ac1b08e00859f18046df8dbb0532258206ec001015200d406e842b0bfe0b3c3c640dd942a0f4c01a80010856037482b85ff047e0344221878107de39fc20187af1b2e07e40658676942b00d4000842b20ae17fc286914b01a23cea33bc67702e633e46cb4677989619dc6378c530262004c69e442b800203642ff842b23fe000406c803520ae17fc215901b22fe141c44ece351ede373a215c5ff149a000406c816b22fe13c4283803520ae17fc73f800101a200d482b823f19ae38d45f480e91b9e10ac30081f71bd510ae0198c2b1b3e32ec71a889d08561bb2509c17319d12276776805d03bf030c0678c7e81bb3a2406e850c800322740a181df00012276750889d006a0004253817f0a1a10e4804948d0f023494640489d800205349358ef48f5f32b46ca40019d420002167c3d3153d00062ff800107a63a142214001859e1f5401a90570bfe39fc00082cf1d0a40246a5478d8a1a129a167c001006a415c2ff823f0f1a050c928908f262249bc16a82cf05c6010473f8d0119ae04c45b58ce08f1b00d482b85ff1cfe3cec000c5ff149a444c93585ff006a415c73f9087029a12b41e7847d09e2317c6208e35187a3bb40008a151426157c7104783818e03246e4478198fa356a216c507230901a669f8c41182a0fdc04e86fd0f0e01a4776842c895f3e948914035989200d40b784af006a05240efc4ad25e2077a298c3d3081112be624925b006a052474290090bfe12bc0b484ad07ae39f479d822b8bfe09ca044c7af1ad900d601a80d1006a02a42ff822b1cfe19f42fe8f4f1cfa437c25384e1189200d4044869f0a6208a43c083ed0f1a501401583551d7514c6115928b189200d40b983d719b633a2115cc4924b6129c28185011d423cea01acc491e7e08ac62485ff006a0f5c73f8cdb1e9e061c19285311cfe19f42fe85170d3e1024295903f16ed14ae20485d90a564ffca0c4035806a14c628084a6806b31241158531006a061c20484a709c21e0c1928e671ad11e0e624925b045615ac298ccdb03bf0f3c204403584560fbc624925b0bb2129c73e84f109c2140c280889d030e102420687f9079e12b40a7856b0d960c9441a8c290a62077c01a81271856305c6cf83871b3634ac68c81fb18e63aa43c18c309a5730bc6a68ea8986330c42164b7787ae40d2115c4a70a0631247a184e11cce49d42ff84af24b61a7c79a86cb0d9a) (ReplayFast.packedGroup 6 0x19545ae895110c22c2c17a89d7073e1a321decc09006e00245b7863b0a2e14542c086b5072e16dc2d2816b02f22dc40ce83f117fe3dd47a08209048d06764eb8a2714360ce40ac8b7e806f0e5c1c28407086e2da2004c51700120674026804f0d8200dc5cc90b9115648c445784d7160e219201bc19d11160674360804b009200da0cecb07033a0026320864900120ef428d8501091915d63608c0a8a371b04027804b235621d44458bca877b002436085ad0b4a18541de448d9d5e3b7a1dec009072e0e14203804b009230241de803507e244c21dec049009e0e5c1c284070d822ff459d83f1209a2172004d2310aea12340048b69221216942d68617176210f432085010d9e19241e9851b25e22ecc70a8491077a3b145858b5a8a37190432585170a3605240a19111005e43541de45758a2e14542c08009213e300a01ac5170a2a00d451d855b147d123624685ad0b4a18545b4448d801216b428a85a50a2e427c30d85808573145428b8f2e806f2dd40c68b3a801b0fc4218400b81da4aca004c5ad0b4a145c28d850b0a1e2da45be843708760024271800b24e60034593817102de1c5430b94711d8e4534802899e801b3b2c601400b8012143c5b78b690b5a192c2d28c0900162dc40c387150c2e08cc4a5400b8a1e2da421b8e270c8216b4368850b09c644245cb864b0a2a169428b851b066a1c7c30b8bb51d9608c47638baf00161ea415c920d154229f45458a251cbe2ad2005c397006e00345938f37001605cc3838b0322ca2c12004c50f16de2da428591090c8216b4324864b0b4a15d4277848d027a33247628b470612002438a82b5040a185a004c17102f6002460147159eea422c67445758a1e2dbc5b4850b2212190432484ef08c212342ba81810e2a061a2bacc091c4e17fc5cb85ad0b4a1c7c30b8bb504620e5c01b8b9f180e30442ba8b8513b2403c90d471f9eea300a1dec397006e2e7c6088bbd18a62e145a783bd0e3e44722bad20d171a0e5c01b8385173e2f5460890a7170a333c2ba4bb181c60f4c5994b69962644625adc35d17c92c4e28a851715522c4a4a5c2bb12952c4e28a85171f4100262da85b700123b2c04b499f872e2da45898c4317b5252e2d2863b0d6e0e5c1c2851517be2d6c5d890a712960a744cf4bef87e2288a5e8c1a115292d3e0988137169d2ed67848bb4972f2fbc1cb4b8d971a2f445cb4e27a44a48ca710ca8d14aa2aac2f78a7e9c3b082415a4b8d827604e45c64e1785560922700d1dd152d37b625384029b7f174435b46c180ca018c3604dbb9a52107c68047718bf61dc26d3d313230645ca6cfc5fb0ba641840484d9b9c1613e470645418a8227d269cc6a11d4d331669c8cc485e317ec17843298d460ca47494cb9997206346264091812216fa6cccdb31d46342a6c8cdff1bfa13cc6fc47718c3a1dc430d4bef87620eec5f74013802600026b4c68705dd356e1229477049534f633491bb0d1d32ce6598e2e9a4307bc66a4ccf83e607ec6d34cb59e5a34dc6174cb38c0238fa5fdcd211b8507960f281dc882b16ac7d341e5882a07925aac3b50776385a58ec54b20a1276627a90dc935704ec0998cce84872d544ec422f845e090c2df44898912013c58e48cf9ab635a44be48b5916a0c0c467496d92da2fec4d549d9996634f40978cb48817102c4ec8d909b2b07940f1802300e202d26c8cd5f026604dc65f4d8d8466304c0d94d75871e10426b7c6751efe3a326b5c21b1635246e2af8567123535a617d8938931324ec17d898892db2fec4b64677879a19da6adc2f7060626e26aac2f706062712625c3030cd2312a6a8c669060609e48e3917a911322249854ca9889a32a26a6c55f05f64da431390ae95eb2efc40143a980560ea24c8caf5127a0bec4c84af586062bd26a5c4bf088b111478b469195161a444d74af593220bdc4e44af3a0524f32434cc13041a1e7a3e2d10316551a2e5798af48c0708546cc45438ca627ca231c65308c5150655a86911375118e13d84630b310e6e2e286530abe19ac44d8d55100a200c3a187cb0f76150c2a08603279a1a2c0f5839b084a04ec23f458f8cb227b2231c58f28b6118c39d886886fb0df404a406784ee019a2a2c67b03a61f142a24d4985ee4c026a3c7a3100e43ea35cc3490d7135167f48e6f278d34fe2d485b10c29285650a8dc2985b30b46b84d3d96aa32cc65f4d3983da07dc6d44d379e5a02f46384d3583ee03046224d2b9776469a07ec0fd1df534a65298495148d349668084d71a3f29fc24a8ab49a03340450c444780ee01bc2234d1993e612544f34915922a2ac2683cc951a0e063c69b4d15914e399c442457f975a091415683168afb15fc2be807a984b30946b740838102020c60d46198b5216c430c4d0981c23a7266ec281056d00968b38025252930b66168e4b19b9340624a8a2499fb33f46e14c939c060d946e74c2d83123422612cd350316324a60ccc2d184a306267cc56710e533ce71d8d1708ca389a670c073299523ee0aa91b091e323ec24a88f095cf295447e8a7f13762b9c5554cdb8ca6438a656cb071f05100e35d84029953179c77784be89d313a4656469d8d3a3c4a63ecc7d1c81100e2018b2d195227ac66d8ca906722a6266dc4ed06ba37b2654cca9200532b66568d9099af01dca5a4cbb8672275a65bc21b0059))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248a133c46304cd0c1e40c830706d512be83594ce880b252c09243218bf6479a178c4af261505963d58067952e14544f5806726fe25d41818a99067a149454d834726520c3c6e940678a4a2a6c47a840504c609a454a85fb28f62a6428a89eb0a4a2a6c440840504c623d41348a9502ca25d419e835513620c842ac8fad15262a5c03388032499059635185fb043a17542df835502aa0a0c1a0933720ba092c0b28b1905e203440b58aa10fd23e0c255846e880b149454d851513d60d544d88a9911ea0c844408a970ca6167420286ab06822e1c5488b2d26aa3e0c54a85a58bf629322ceca99152e194c28a89eb0a4a2a6c1aa89b111ea201440188090f961eec3ae90a30ede156419a833d12ea05541418b87152238049a9879f152a3c2c3eb8d771755101619084048a4b1eac54c88f50bea1af428a89eb0642396c0a9816315061b143728813101e3e0c3de86df0a4a2a445c3840592ea2e8420245258a2a27ac10e83470fa606d40548321110219647e08525067a0e144ba8eab14990d2e1a585dc8a2b145454a859d12ea0c8454b9073153223d419c924d042a09a496d8a4a8a2b169419c87550a2a2a6c34f832111ea085452580af0bee2a5c9268c8b100a2c4c50e8bdd10a91d562ce834d12e914562d28a9706420ce492685150ff9169654c859d10d625d22cec7ab15320c848cf87fd04f20cdc743930b11e914567268f171495125e743815917262fca0fac1f5092e4dac51288d726ba287a24cd36b143d125e0fa8a23069650f2227c9511caa28920fac9d720e6254450c8673066e09e48e387550b3a1eec39b8863144a145432b8303299e16947d78499092e18d41b482a1019607d422786ec8e133f5445041bb8cea196c13b833d05ee245c3df8fc10d5a163435f8d6f1022205c08987370e7a1d748a182a11d663a040f881a903761c2498a47bf8ffa39343df491785ee0cf432d924b06d216348e9875681ef049407b8b688e930cec4e788290ffa203c73845999cda1b7c5c542678672085476b8e870eaa202c40487470f761cf413d876f0ca616645e982fb21460b1c133826513b20daa048d061012109861ef85f7015e439c10a8159122e16843a4874b1cc6032c397877b0e32114c130947f212a065c0f583b302561dd240dc18303020344664881a9703157c2f744b789a60ce47fe84b696ff11345f94b7585024042491cf0b1755247e13c865b0676443495b491d92ee0c3a48dc3031a79156e48d855b1246159c492491b923e246c48e4b71843e32da267c1430242494422e84ce964f2c9c034452d867a14b2425ca8f150e286c4b985ed0ce217344254b6f82aa4cf25b4ccc923b20ada43cc5d510f1173e2e7857d0c292d9619e893492670cf419c893296bb0cf44a949db93b6285c43e88e096b70d0c4534b51a3be28425a7cf4d078e4b2c7ae942c967f19bc87a46918d2227a2165c9d7144a0b2c4d347f7842a1fdc3188b809677244c1348ae2964f40242c44b21a5d6162258fc2ef02a2080a004c0091a710ca600483288c17002430542f180120bc2589c0091b3d02460048090845f00241174b0b801249da11dc009047523ee00488fa921b0024486429380120a4a583c00924f1089e0048226960b002473b422d801208b2349c0090d252c0e0048c3295e7002464b49d580122752112c00904491486004852095d700248af4aa180122baa15ec00905792a7e0048b648cc700243314a3b80125062504c00928b126d600492dc933f002475248a1801222824c4c00922d125e6004926692ef002493842b180120ac2308c0090c21252e004919891b700248fd48d980124392447c009111d22ae00491168167002405940f1801203c2445c0091d8111e600484789113002475848798012353a43ac0091afd16fe00485be8c9f0024327464b925a24a449394c90c950e861ce947e86e70dcc1d0486f9d2227da434c653156d21960928123004201bc05a486195f60e7456a485d8b8e26d23f4c0090d3e39422b2d10b21f62892182c66b060a159434647c5a1fe24b238fc4ab0ad51c5632d865912ad1b06134836e8d6b2bcc325c66b0c81192667693388c831794a2f463b85f62aba0e0c1c1036516de5048d708b6b0f2c7af45ad9aaa26220f2cebb03c9169619b8d508aeb01c4434453d8bea2222224c64d0891146e3508a9e8a2f184c3e24099813234da28ac337189112362f58ece880f194c5fa43bd83323692001c3b900050e7e15f853c872f118443c42c78cde0b1a188c5c706210c4e0198ccc836f19ec3f4419d82620c4a01bc8d911b500d67a781b6801306740328061001212c41cb4009833a1b040278049001216b42da86490a2a169428b8037072e140c2838c09098e15d49188615167e1a2c01a8bf109aa21ba1cbc51b033b48c46048b6f033a32b215cc13f234d0676604819d073e00dc1cb840705710e7e2ac80090346192c28a851702ea05e4589904f0466216479c8b5112f225dc2ae897c833b302401b8b6f00120e5c1de848d163e0fe4918819d073d12366048397077a00248248175073e0fc45fe850518150ef6604803716de002428a85170c76160435a83bd091a16dc0cec17702d22dc40ce45b7981218ec28b85150b021ad41de839f091b0e5c203c3f916410e7e01b86410c92192c28a85171442287c5128a270cd6) (ReplayFast.packedGroup 6 0x1f4663813f000637dc1708c7f1b8642cc95291a701b244ac6e48c351b7a04cc0468d2d1eb637341718cc5019a498c6e5408d827e000c6fb90b3234e372463f80d9186a02ec37b808c817701f46638dc300064a948958dbd02661c148ab407d80fa36f45e480ed027e370c7668cc91d6a05d434982e3186a372c6e68da9198a04ec02280ba819b02f401880cc817700c409f80032166469c05d80d31b9231fc066cfa3254d01f607681108007000c67b807d019a372c09a8cc701da04ec6de8111a562370a066cdc300fa000c67b919d019a49cc3d48cc7026636f2066c07d000633dc5e4847708da193c0aa8ec5198e04cc2c38dbc80fb033403e822d1b9502760688c3480fb373c0018cf700fa331c06681691a5a373427892730a0a11846e483bf02ea126c61a879107ee1e0c957407d819a373c0018cf7013a050401984f1179214142908dc9077e044469692e501d24904381807d08c230d47668123004e0b646d4804503521bb488e81e91ba2220c6ce41118a0a37240ef8110813b36f404e92e51a5a048406641dfa3de077a090c109053205b46e04111800633dc8e18461027e03d46e684f10a0a4acc6e491ef187e3da41fb811a813b03346de8111186a13c43858799071237443838723000633dc09f80d902420f5404e41218242000c67b813f1b7a044461a84f10e161e641c48dd10e0e00cc5e48dc9077e126c2308ecd024603441708f37198a3084171882f05ce222a090cdbd022230d4278870b0f320e246e887070e4604846e481a981a2077a090c0d9000633dc09f83d5168a080c1048da903523672088c4f10e161e641c487070e4601f46e8800319ee021c6ae83d5027e038404ecb45040608246d48d9d0536446a03ec70b0f321c1c37c84931b9a000c67b84f11b92143c1df83f7027e126c5d184611bb9000e06681210526331c001878305a1000e09081e11b9a3724088800318c203449468c3500fa4a0a001c4f1024207846e6822d1b960a4c66380031b920efc09786f70f26126a001cdc9077e04bc696846108ca371c0ba8c350f0602041fb809d0dfa1e1c81f84311b8a1d9c0018371250e3742168c17518690a4e0f08d2d1b9a04a407581211b9213c408287070df208b46e583bf1f1611842328dc7207e37141f88ba3186a036406881df077a0e3a116c5031b9d07860f081ef82d2331a0f0cdcd024237248f78c7f0252039c08d8131a2b64a9a090c5051b9d046e0b58c34819b3574043c087033236e4809875e810f373c0d0840d1b96021c230847b090612046e38121198e00cc08d83b5008e04c4066847e8237031405f8c3501a231fa066c08708f6120c0668d2d05a22f240f381e11b7a33140fd8c210356374441788db0c9e046c75e81ef064e0b7457982930b5214a49d8822d277d07be0cc803e83c30b445e481410a4220b40aa8da903de49b46e8412197920782066c40d010e12046e3848308f611841688bc91b864ac46de8121019a331c0f0ccc911f63b12066c18b18fe372c06684f903c103366e58131019a07867fb8dc8824336f40f38cc503f630840d581e105c637442a4902c819b033401983b5008e20ac24f87070606041a043c0871b923fdc2068dcb010e3724375927305a204840a08cc7024a0b8463f80bf1b860b8c66281a10c711bae1dd83b51b8a371c1bb91548c7336f40198131033b3cdc383819d1ed5021e6e1840d1b960efc06682d1024205049398cc7006601bc092813103320b8c6d48cc5008a1bac37b808718fe062c6968a13019a331c01986eb0dee30d4046d2a71b99021e05a8087011a30d49108d2c85a303d4168440d9b9e496c92382d19a5a00840c580b918fd04c65e48139026e04ac0988dcb1b7a33dc6638cc901da49cc16d82d10c7211b432743bd80c201d403b8d62871f04a407388e3020a079c383870b161e0f143b287991ba237141c6856f1f1106a60d4838f2336331a1c7c17b1b820a5c88d409b99863194661809a8523378c61b8ddf0ec2320a0d6c4eb18f9049e0d08164821f0d1c5968291043a1f4c0e282210bc2008c78f8f3d071e056c43a87bf021e06b40548126835b3c7c05483471d86061c8a08f670f5605940d687af077a134c55a8a55207625fa1dec973151a2a2c19e9446835b33646f38e431c7620646ff4127830e103403b8f4a821f0d1c11080231e3e1a8c79e821d0fa606ac0e281ad01520fbc0ad8ec502d2043c0a3924326e2049c2048ec30f5619940b28c7d1dd611e442a83bd185d215662783bd197a35f404c8ea88f7f0a4410e834702b63c7c3e981c501521efc9c0810f2486102421b91028f7f0d1c10e87d305220714a7687be90330a64344897c8f7f06941a3821d0fa6431c78f438f8b620e3c82a479d8bf609ca274c4e902c90e3e78f8347043a1f4c10280e30c1a09ca148c38f02b70a440ad901c871f02a41a3821d228a290477087d31e3e08142f0879d1cba40741448b0d071d1e760548347043a45145208ee10fa63c7c10285e102b6057c1c7802d0c1a35d21c7ca41220609cc08780df23e205f41c78e188edf19d4a54443d887a481a3aac86f151d1b964b981bb135d17be4f789e713d217bc4ee46ab89c6142a2facc790582316a2eec94b1da1167685283df0f3a1cb22a7c15907be153a292c115015e208a1d2c4e11cce138c1d2451583fe)) (q (ReplayFast.packedGroup 6 0x19a42cf42e7862a33a2024cc931b2d0066024801910da02bc41242dd9c16104c70442d19bc6104c6f042cd8bd252aa156c3df0c4e18cc25b42a58306521c0c3425b84f6096c02590ae853715dc3cf429985f60bdc4be429786d23c5472b4293895e493a13ed39b20f108f63978258845b15d4139420982aa2cd432742038bc216fc10f8d6a83fb4c643c285c283df138426584c90b62190c8dc41e983de17ec4fa84e103de16c426584c70c86054c326863d20ae5124a6281df03d2082410182f5045a0bbc0fe8e610d16228a116c4e12892133c961850a84071384265901328920dac1018199099e142a104c75b0eae1d0c73693c70c95080ea6a836a83d30c3c0f441ef89c21a848dc86d50c6e190c340891d03d326846f441df8a5a52c40ef41e18bf6267a0efc52d13e9069e05794150a3e069a0d4c7b11d05069e2f483db0842105a0bdd00123921ff20bbcef3030105763068e74828333240c2412d9fe213546a3412189a6046e0ac811a81d70f7c075411b9d2a125c3fe880c81eb01ac35640eb8672056424b87fd101a226c3a5862518dd032e6bd8c9b031a343204fd37306b502760d08b9c813707dc0fd8604810f366c6b940838852057203ecd731d1634ea032c181030a018e06c81a680c341ec88a867f1295017e2ee8477211d013e28986ac809b1394000404b8ab20c7a00fc3dd1951007607a907a8037143c28688892515006600e80190036322c0258c6d0ad60c94428401d80fa320c02f8e9d009e328400d8c8b02da318c0258c5b02ee313400e8cae8033006c645804f1942012c62d801902ee05b46268c63195e1f9400ec4f10a0a140c6518ca707661194920401980960c6403e8c8300c2017c031806518da16242b5801909860c5403e8c8300c2018c5a182d711f60c5a00dc01f067200740438c71003605ac99b8850803f0074839889e803b021c638801b02d605d4626833500fa320c0268c790096316c0308b7318ea339c3d5801d003e1fec42d401f865e40741668846803b0cf441c401b803a006c60d808718e20074655801f193a0fe40b48c63010601f4641804d18f20a54156809f18e9007e0438c71003a05a46318083183601f4641804d18f2007c032809b052a0ab463a839107de027a04dc01b003b0cd403e8c83009e32840268c790096316c030801d189a2dcc63a809b013a339c9738e8f196214fc4238555107e0cf4457409d803e01941ca8c4d0096316c0268c7916e631d403e8c83054a0cd4866409b8096316c0268c7916e6021c638809d052a026a04ec04b18b6013463c8b7318ea0274673409b809e328464e83b10096316c0948c1b00fa22c438087070e161da437c87650f32026c0658ca708ca369c24e83730f6a0e2a065c04f1942012c62d812901ce46541f78894813b32740258c5b0252039c0278ca10a3a02366428104810f0cd40cc8087011a006c0c3408d811a31d4119809986ca000a046c08d189a021c00d408d809a31e40258b7318b5021e0268c790096316c0438c4d011a3cb4065800304662dcc63a408d852a012c62d8087189a22c438387650df21c0c019812b009e32840268c79003e0b846908cb1011a31d404c86e722b2327404e851d071502760268c7903d6000c1198c1b25ea026a04cc04f1942007c1d8811a811b0a540258c5b010e313445887070e46013488d8c78810f0a540258c5b025601f4641804f1942013463c801f00ca0ab463a808d010e306c88d827d0e420ec437b8c9d25320282043c04b0332021a046c19900963cb4043c16f18d901f6026804b18b617d404e812100fa021c626407d8282306c018809d009e3284030801f00c601940bd8c71013201f41db83b107660ed46588c9d1946329c1c89159251e0fbc63a851d011a20cc97b407d813a01340258c7918b604b403e80eb06c6318c0b88c8a82f7306c04e804d009617d463c81ed18b604b403082e102ee05a46458c6301d632bc08b870d06c2000c7a585050a06328c65383bf0a4d05060ba817b028231c2090c12118ea06a411e8233191606f61b0800283530a5400e812118ea0274026804b0bea31e40f68c5b025a013c65082e1183600c40d48c4d16d60a643888c8b0462000c0638ba719aa0ec465892e7193906a614a801a82830d8c645412180960a6c14b8c4d191605dc0b88c6c8237456464e409d8096316c0278ca108ca329c2308ede811b013463c804b18b6017c03185f5011a313400d8295037a1c8437b8be904e6000a046c29b010f221c5b5407d83da0b043ba4003811a000c0438d5d013a01f463080d3028a069a04ec0871aba01f40468c61013a331c0438d5d00fa02346968c6101a6000c8bf8dcd1b964b943838ff70df24a046e4408d9b9a023408d8dc7010e357403e8cf7000605a466381211b920ecc0a08c7f24f6372c23284f31f1505066e680871aba01f467b8169198e05ac61a81211b9204a404681308243021c6ae816b186a05b46e08169198e023408d8dc700fa33dc021800325d63d9c6848c7f1b9636f405e83b508ca2ea462291530e020bf43868b6a811b021c0468d5c8237021c6ae808d010e357408d8dcd010e35748f78c7f02d2331c0438d5d00fa33dc0948003020a04c43838dc90df203841e392e12545044606c917e81770f2c58e854b0751023603e8cf701d6039c0f78d2c80fb) (ReplayFast.packedGroup 6 0x170435b42cb866e0b2a133ca250cd21eeca67895104ce040450f831f144e172441888d6863f28943dd8669299e0b2e839895084cf2894511876b20e6289a0abca250cd2204435f85f314210406080865102aa197c4a88a27144a0cdc18f410186321af40ab8a21020209fa0abc15700963c344078e6d0dbe099c8778a2684cf203c736886b12a2493c46b415786321af4133880f0596055c51342cb86321af419c86091e1a2884080827f0ca205544a88a2504f219a431a42679cda1b7c7cf8a27101a20a40a9895104fa4e3c11ec3e90999055e0ab8f0d1441055ea3481018d0a0b2a036d3390819012e036816502022a34025833501fe27a40ab897315160c0c0e6c1a106d620a43ab4157869a012a036c1571512040454680ff13d223cc03693ea82af04045468157047a2a3a0abc101039a2a32080c3530097012c35d8a8c809704042ea804b02ae2a3c0e6c4c712e607342e686d91435055e08080ff13d20ce42fd815711e6507c52441cd81fe27a419c87b0820303fc4f48339151204045478edb1515040654488f30bd6171407f89e904d214cc86c872d0fba25cc246860503a2156429c879f150a4c6c543404b81fe27a40b2804b15121664479404b82021ff474388050ef61cbc4018a8b009629d407f89e9067221dc43d81cd150a1724479826710624c2c92789af151e09d431689730d0e17ec5df85590aba2a1c2a9855103a20e6420c8a48839b040407f89e906721a9429e8a8f11e61ff474388050e8603fc4f4924f12e6073429c87610d8e184c374410180da2a2c07f89e906721a947e08783150a02a427c88f3020225ca2ccc5c506722e0c13485330eae1f741b684f7281514ce19c859881ff1eac07f451581fe07660aa86b881ff0d1c546853302aa4dfc99b815f0a2a26bc9948a8f01fe22ac2069339038607641698baa8a2b14cc99b815f170e2a141418155043a2a341a388f3057e4e44545804b26aa29d45448aa1081a175499c81c3048e1f5c28a453392e617b44d7810f151a0d1c479833d1a921b9417b8a89151e08f47c185328bdb2a341a39329151e0cf4263853c882b10541fe8f32869717ec43c423da37a29d4545804b80962a3c11e869127e61b9211eca8f08c203fa025c23d069617b41a6897300964f444f4404b86060cd42fd866d10521d5c3f983690096533a2f6c34b265227a4230823d069617b42539093067237f22f6c7ef149223cc4f480af0672322c05b8e8516f90d2e11e8461135e0bec231811513d20d2c50d85910bda25cc141834116d20d0499b828302aa17ec43c8cfb24024df4840912f164e070c1de87e88bdb0cf487e8fbb1cad16469bf8a60847b2a243ba8461047a03fc547423d91e6194c54493eb13d223cc5448a49015e087414483550d0209a42f683331136164440281d104791dd633689af11e60bec2e286530bd609a49aa8d49238a2a149d489728d6b17143299351073a1f043e186b50dbe1f7c44d83611ded1d8629c827d11e615642bb888f150e3f0c4d746d98b3e27a434d8a49015241cc1a684f9151a2a1436c85110b921d845448f21266a23cc1ec87b7042a42aa3b0d0730b3e27a454688f327d61b6632c865b150a13e44b945ed866a0ce496c89e8869726bc1a5810f170e0e3c5428a8911e607f454385fd07290d2e2cf8a8f06961e4c087459f8b3e1d82263c33d0cb60a545458669098e4c7c4f444c78ec2286c47985cd0db103fe53a8f25101e1b7c2f680ff052a196c19e88290d5a27a42e68761143503fe53a8f250bda25cc14080ff066a0ce44f48b870b3e2a2c542883d10fe2a2454385d50bf21a1438484c681ff17b43d78a8501fe2a2c76d93fd151117b6352877513d217b43c989728bdb1a9419e853c81ff2a1c33885ed0d7a1ed44b9865b01fe212c3b089e88f6b2e1c4f483390f691ebe3d78fc08f6b13e450d85cd0f632c244794793951a2e1c54285c90cb2087429e83350f26204c40787bd0dbe418c7c180a9072a1f4c7f78eaa8a7b14f43d7c7fd1c9a1e4e86b88f28a7b2a343c18fc1150a13e44b9810f13d209e429e88f28f071e4c5464775951a1d244b98783139e1dd43fe8a8509f21e4e7c190fb14351e0e19c8a8c8eeb273c774476985f653fa3b3c06b1135035e06b80b28ecb09a4001420988963d8200cc0190411080e00c82028ec300643df410f8032043a3afc01916e1173e00c85ce87fb00641fe474b803237b228bc0190a2d15f600c857c8e47006468a44038032100a390c01912191bae00c8bc68893006422446e780324d9a349c0191109192e00c8d628c73006477e4039803200e2313c0191485001e00c80068beb006475645dd80322db22e1c019169916a600c892a8b4b006454f459f80322d8a2c3c019257115d600c8b608aab0064427454980322d7a29ac01916ad14a600c85348a4f00645a544ff803213fa28fc0191081146e00c8b488a2700645a344f980322cda279c0191665133e00c851a898f006459744b780323dea127c019049d12be00c8b2c893f0064595449d80322ca223bc019164910c600c8b22881b006458d42238032088a1dec01916310ede00c8b16876700643f143a980322c521cdc019162100b600c802c80f7006403d4395803229321c7c0190b490e2e21187fe86e717a41cd43718bf616fa192ce3d1ace38a218fc27905fb))) (q (q (ReplayFast.packedGroup 6 0x26c4eb805d144e0d2410e85df036e28a40ab8101143e438451241018136275c02e936b144d026e0db827e80bb055c02e8951067a06dc5148edb144901760db8a290202275c9ef8157036e28a40e688d704d217142f3885f00961b144098811102e1cbc3bd87cb0f121d74a0592b503b22864339844d03ca026c02e84f109a631ca04dd0a528fe02bc2128213248a096202ec157036e28a446b82690096179c36288110f12205c3ae81d9143219cc22681e510261f2c95a85c528160f0442f88630136067c02e85731449026e0ab81b7145204044eb834311ae09a402585e70d8a20443c488170eba076450c8673089a079440987cb256a1714a0583c1083a0a0c2ff885f10c60dbc17a809b16b60ad402e933702d205bc0e48b39242a30720f2c19b08ce0dba0ecc1b7145204044eb81cd134e0d0c0ab85e700961b144078eff0506055434388ab0862112c0a982f2839b06dc514810113ae055c98b8675050617141a18a2519f207920dbc15703b200042ff8231036e059468081a11b1e34ac952862122823a748408281000613fc6708cb2836f08c4512815703ea073433e85fd2372284402585e904b6269c1879073144e06dc46b423182ae28940ec8001046205946808de506060bec4a889a720e60d349ea8a27197637f2118ca2503ea28440e6867d0bfa46e4025825b134e0bec118425b83b228642268355059508c60ab81d9143200042ff89a7022a33ec88a8123133a143a0e6ca21144a076450c81cd02ad07d651281d91432055c7a78a21039b28440e686b5144d076650881d902ca138c0ab94d711ad06de0ab82690ca6171417d866f1a924d548e281b712a107965c38a1e83b3235c0ec80af142107660ab82690342284427885ff084610fc0ec8d59222631ea0ecd1031e963b2c63441cd944a055c510855f000217fc5088e6928da059421f84231a0238ba0abc1cd03ca076446b815712a205940d08a25281e4f444eb415783ca0a040e6888f02ae288451187ef13ae2894335886b144e0ce413e834d143e17242ae8af51f8107960ab8a21134e19e446b81d303b2288c0e685fb1422075c50c92d328460d5c05781e50ba20d144a88fad1f52156439f947b0e5e098c12c41e59442235c4d381d31f0636d46ca8caa83af074c0eb839d0f8e1f243be86e30831076651181cd0bf6235c0ab8a2103b2275c0f289a704b60bec51241e5a37a28643408a11298e2f0c02541d982ae288446b8a23039a1fbc4d381d3237a28642fd887903b225440aa834126fe4cdc16784ab26720ef408a87e919e107660e68a23237a286446b8157144209dc17b8545142107360ab8a2111ae17c442f8863145219c40ec8a2702021afc4eb8811101e205c39e87bb1dfe1d740e684f103ca254453c833d0cb6269c78782890b26289448d94cf18960c1c182819f0ac60d4423f41e582ae235c51481d9144e04044eb8a210be219c435f8283170e0d0450f887f1449073651085f10ce2289c35f880f0dbe04044eb8165039a254408089d705062e1c50f9327286a012a0e6ca27067a196c35783470399076651481571442289408089d71e1a20443dd81d912a20c0c810849883b328a408081d913ad07163298768836f156429c8a1e82af288c0ab88d7038a28a45128669036e254488788110f76533c2ac8a250cd20e8c50841cd895e3e0a0e2c1b712a24c1c5128303144e0cf40e28a1f1f8220243ae91bd1f6605920e2ca27067a175451291bd0606195c2bb9473250a284429b81b5038a07340258f832216200c3fe87371e360a7c3198f60839b0cf45128303237a059434184e5039a275c1909388836f254451281f5145219f42ea81b7143e51a42bb8a2728224a1429b8303067a071414d85770baa3d3ca3c81e5226608c46ec41b783ea28a433e831f12a228944d382f90a22286432b830f036e05942538d011bc906dea6381b700950c7e0fa8a290cfa289450c866d12a2235c3f789d70d3609e492787470f761c74227844d02ca531c02541f592a207d45138a19104e275c2fc887907b20c7c1448f25101e3bfc1a8d435203a47ac025431f92a207d451381bb134d00562fc843b0029055e511815710d6289a0abc31f13ae055c13fc1011451055e18f89d702aa055c341827f143e1a948de83510c9a0a1c1408285134e0d4c7c184e50a910d4e29d8a2486a305943528aa10cc6112c0258f8302b246dc993431f82aa055c341827f143e172451286530d4a0a0c45086630896012c18f8a29237a3e0c5a8431f8d06055414186630096228422582230cd240640a986c3101e3bfc179cec9097d055e0ab82f3145204049ef89d685e7055433e827f143e17240ab94c702ca340451284a70d4217e418f888f05e6275c19c88d7297e054c2ea834d075213046fd431f9432269c20281151a25055e508804b07be2864512866d0ca61a540ab8a2909de50ec3a685f3181a204c4078eff23d2054c0ac89d70686406470182110d521f420abc44d02ae1fbc165c8d710fa275a0abc67d1e9e289433685f9134e055c1cc8557134e235c5e2826785f60e5a0abc115089a11a43c5877b28fe235a080c15714420b2c46b8a27106217142e4810082af055c1338a250aba157c080ca1f0202288a165ca250596165c33488d710a6443c8a48951102609d40aa81f506a253340258a1110ce) (ReplayFast.packedGroup 6 0xeec1e183b5039e1c046fc8df11c0a37cc200870d0a8e2dac15f81af1b620b046ec80d707fa0222006c0251bfa0014681805919a2039c094804308c211946f981050e0e00345a9807e801b0014681805919a2039c09481050e161e64383876d004a37f42328df31c06118402d84a101e635b40068dd9288e07b405d8db0801b016c0f3814b022238140fc85731b82037c8a083c50a0a37c46fc800d1bfd04460a580051a06016466880e702520ff41e58df90a5e12dc08840f38332001468180890312404c69940c582d630e2012c0c51bf20014681805919a2039c094802501e647bc0b58111991630e40988dfe81e700940029013011100960028d031a6600940c48d6c81ab001404440c5818a34cc0028d03031e3922062cf67000a4bac044405980b205a4012cd33000a340c0c7802481873fdc6fc409f82d634ca03fd03f1be101660028d031ada014402c8dfd000a340c6b6812b008603bc6ff816f1872031404492eb201637e400183bf07ee0d9c6ec918f1a4e368202ccd6d000a340c02880591be20f3c701807f029205bc3dc82a5095a380c077800508e2137c45094db011101666b680051a060164701807f0a0237e46ff83f1077235b405f80051a0604ac0218be11872060c15281550112402c00183671bb20a9c00d8e0503f23aa203fc165029235b46ff84f7245237e202cc16f00a306246994005800a380a012d11319150016002809f1bb201fc69980250a0611cc8c8924719a204cc7f18df3008e49646fc805900a2044461c40599bb207b40fb81fb03e603b46d88dc11c0a36840798df080a30c4c2548df0804b001401280511872032402c4051804a030c0288df28187001409f80d12566322c01480c306ed01460288df1000a027c6ec807f02ea34cc6688dfd1bfe04ec37d805980b237e2028c005013e376403f802502ea34cc66880e91bfa01446e092e50e161e6409f80591bf236440618389191638141e880d480b3141415c405199a2014402c8d351916473c94640259bfa00140128c3902ea01fc6998cd101d2027c6ec813b026e37cc02383b50dda07dc0f98dc10466368209bc07f1a6603a400280d9013e376409d813f01a20e3417086ed03ce07ec5878e04804b027c6ec8dfd027601fc6998005027e00946f98481071a4acc939802901ca33448aa8df906a20fcc6f8837501da1bb2012c07f1a6600c404f8dd91bfa04ec002813f247e2f8402383b5004a3cdc383808125ca3342040d273072e3322012c07f1a66020404f8dd9000a04fc0fb81fb01da37047028025093e37e203fc09f1bb200148e1925b02d2118424089ab1be605ac61c91ef191601fc05e8137057237fc6fe8df91b220fdc1b78f68826f37f41da804719a200cc6ec89ab09e2141423f8df901da009204fc00517c2148431f8def22561ea416a89d1254a138c04f405385b20804416802703b900966658df0800b35b40028025076e37f2012d25b004a4644068817c804b496c9ac4005800a06740c58df3000a35b405f8dd9026e06ac6fe838d044a40fc01280d124e637c46fc8c390272014c56c4225831637cc0d58dfd071a35b400280bf05c249cc09c41ab831637cc1e48005255a491a0c5cd6d0356496c69982251bb2062c9238c8b00423cf41b38002844b00140ce41ab800a49cc6fe83b51ada011c00280bf027206763d48dee8273334409c8dfc81db37640f980ec827335b40198dd906ce370409c819d1bb207b40f98db11b4206ac92b8dee81db08946d04005874603b42398dfd090237cc6b680bf000a0ede27a8dfe800b37646688dfd076a35b409c846100090e8e1db83a31a650ede1db8d6d01a24d5a1dbc0ed02fa0e8e4e88dee817f031405f8c3901a2322a076c13d01da11ec5f0811f072f0734762438d877e073c1bbd1551bf108966ec8be103da07dc0fd8db11b8208947024375808e40fc6f9436f882647bc64541cf876a0eec6f983771be103ce0d580f3039e37649798dee81e720bc1028be101e646ba0e7c0071bfa04ec17a83bb01ca008401481ab040a334434981cf0466147461c836f07f237fa1b7d18907190d4e09a8033077e44d21a8c42b22ad0d1626a8aaa860308141db4225a2b200a411241af86ee151c20092970a9606bc98785be800b00cc24d8f8b0f221e5400287031e6e0c04084433b84d22992191c33b15490c1633585c70abe19043c293b6859b17948e2418d984e306c0c68c2e84fb41d43ec425d89a209f20dcc3df02b2097431786230c5218c41914085815e09a42f48423059a1f6c39587771daa4292027cfc10ffa3a1c9e388030f7620143de86590b92013c10a85f10aba0c144648b77269e02141ba81b886770d241a289f713020cec2e482790cba319a1a2c10f06890d3e3d58a4486931eac55c43459302197404d85cb0f562ae404d84d5067a1acc3fe809b09aa12cc3aa8e5b02a61c4a190c35f1d6d006622a944b00310c7e577898903010c1e26986a685f30d746b942f3890a16dc91f8aea8437086c6b042db85a62e6a165c5d712f90a7e2ff82690ab50a6e9cb818284ff069c469427d88523c643cd834e84b7060c0c28145234d096647f8981281a2ada118ccd7234d07d614488d905de06ac1de41e5850205549398b0705b60ada0ecc30903922e6a0e6c68711f506de7328aae820327cc18189468137)) (q (ReplayFast.packedGroup 6 0x2bc647428b8c8652e20c8c64d051603ec2a4414184f611340ac87290e2e0642008d0c70021007600e8140864b137c9e7942706b63842190c5810cfa15b218ac6870cc50c4e13c86570fd50c262ac85670a7226ca09fc0a9061e0d349cf813e84ff251413f8942803319fc9a28018856b0a1499c81c3056a08045b742dd869a076416cd39f05b10b6e9d489ec85b3178405485270593086c37342b182b20ce45bf87fd249a165415842c1982a0fdc71186fc8573294c075804a8563164c73142af9326244c572940d14010ab64b78a6f11de50344f242a7868605a4152c2830f990a7632a866f055d092e1df92ee844b224c29442238b66168c70b824a840711b40e641fb8bfe45d20f2c0ef056106fe05789e082670af40f24129a0aa02a463b401b803607ea082c07b0bea3872081c1290205006e0828c05050604f430e81550d4604cc15b814f00364bda099c14925ee052425688890a1904160fd813d050605543518105026622242c281648267041425381fa820b407c0af828303f61a8c0aa813d0a1a22240df901f01de0414015813308ee117a099c1fb05061a8c0aa813d0a1a222480f821d1d6e1fa425784ee820b0a0c10e8eb70d46055444480ef005a04141f483bd0fd213ba082c283027a080c351815511120bb40a48e8500f604cc1c186430baa04120fdd1e3027a143c34e806683eb143c34e8164837f0a0c99682ba835b25dc949413d837e06b409e829d0806142c277847705910306060913c837f0a0c0df843b0c96080c0fa83311e66105470e41bf81c2469c74e82a6835b4f7c99b92eb027a06b434080f7037e0e3c0aa8dbf053a4dfc365850b044906fe0d6868105061f340b49336835b1a8c0aa82830c9e06b423b8f2a835b04f40aa838f0d460a0c32785fb1faa21e209ec28302aa04f4550867f086217ec11192d90506055443c83bd03861fd499c413da0be0a0c10e8331027a0a740aa86a3039a28240d981ad037e07ea0d6c513234e06b40b241b38d46073414183311d6e0b6c0d981fb82be10320fac1691166081c15b413d843a01bc03b828302aa1a8c75b8331027a0a941af81fb0d0e0b6c45381f502de18449df42a5850601dc037813d054a0c8209ec28306623adc4e8813d114d0a9e08688a6853b0a0c14e82b7029e0aec10385dc853b05242ee828302920a741538f33041e3872153c14907a60ab415384ac855b0a0c1988eb702d201c40a4829d07a60d7c0fd8ce8854f46f425842a583f635a214ec2030c4d08967c1846e8407082c5ca41fb86120c2c03d41f78a7218e483c4103808600cc08141f399a60a746d141e98dd64d7a0e7c8031022412a0d3ca71125d0676539893082fb08740d38331266e067467a817c83731c3c7208bef1c3d06be26a809a8357052c42341a782d601220cec04902d60cba0bec00502fa000a0c5c4d5009501260018005009205f61b08de8828f0cf40024049843a4744122925f06562eb49df8ee71cea05f40a382d7210201220a3c21d24be0cac5d6856d05a6051a0bec21d277e4744122925f06620cac4e88bad1dce1a8c0be818b2102052c169831702aa070c4bc8989033a057c244802d1f0a0dfc7208c471c3e0c94580419d848a070c10e93bf1dce47447b3858102be10347c2847d187a303c44e8a3e8317016c0c3417d85ae051e9499081062a142c5dd84e8827f2eb418a413b85322d944d0401d803a33240c34139a04a28c451b8a44826f150455c4133a6ee161a098c69f06e104ae61e809a822325dc1af410582c613bc7ce83291faa1fa2079d3211a0903b616e8c9881cf4e9c1c883cd0a110376375947a81b7079407b40d789a60ab484840d5841a3c4432580a907a25362064c4e309c203541ee93d101ae17ec06d890b11a653940ac87a51016441446294950191036e06d80d709c64f4406a83dd13ea17ec15f80dd114a098443e83370896223c4c540dd8372170410a8159089a5394a2b859c81b7035c2fd84e327a203542708a5d11de2794226821518b20cd406e80c9915a175421e81d900f6144c00a85cf0191035e27193d101aa0f7406b80db14da23bc4f285c70bd653943d087a510161fda06dc8fd09c603549e880d7089a069c43e8a0681af2b4c52e890b13f6171c0dc40d5943211349e889da81933f2c0648a2f1582298c4898a0115c22b741ed80af073a17dc10a841b0efa1bc2064ca55013627d447e8aa30b9606e2062d0f10f46026c7e985cd0c4a18ac85f40c38aae4a1c2a940bf986213ba05ec15512ee337205dcb551c360ec471240198d42006204fd46d03d10236323820280c31a7c0304089872a043a03fc0db1b19016e0a3857e80b322845814051800e127c284400d9bb638343448e12800b003400280bf1ad9001600680051a06014464580bd031e027c61c405181a2003461c80c901850036012800d1b220144002808900b637cc1e3800d09e2038422083ef00a2322c0028d0300b233440738129020a063c3838d330df24a8c062405b80a2003427880251bfa0014681805919a2039c0948043076a1bb406a80e100b637c40128dfd000a340c23283b500b23344073812922a6465404683ef0ade519c702405b879a079c076814b00f501460068025000a340c8898d6d1fb64bac028400d801a00946fe80051a06016466880e702522f847c58105077e) (ReplayFast.packedGroup 6 0x3a0ca04855904c623942df8d57254a42046d645bf8d82074c56685fb10f204f430c45a9866a0b3c0d085a9138a2b3c484933703a60a9c6ab45a9866a03dc14181a10b524cdc5c3943502a626cc99f89c88b5304542d486cb1a3516a685682a719c9167619c89f309ae0ce484d88070dc2068468c84fa8b330cf426b897d2136201c3708e8312fa3e3c24a89628b2f0af444784ec8b0f0c0c6f4407f80fe086a2c2c4d3145509f62698f8f0f5a3bfc36f827c86e30dc41924575a90615d2176c2ed034a3a22176c17505d906e6000850303321a0479581b885db0bb48bf85070b031024095432d85120cb20f4c5fb03d115fea35804a87ff0f5c0a7807a851f146c14781c307fe0aec42184ca8adf008c0138648898313042d445638f562e3a156c7ab05590abe3d582ae826f1eac09b413b8f5604ea0cec7ab033903263d580c883bf1eac0ef455f8f562cea2a0c7ab0a8115263d593a48a8f1eac43045458f561f1229ec7ab1c4114ee3d58d1e8a6f1eac48a45338f563492297c7ab15cd14a63d58a34880f1eac20340378f5600da09cc7ab027109063d582408a4f1eac36d45238f56532228ec7ab291114463d5949489ef1eac4d044e98f562342263c7ab1f0512de3d5913689631eac89c44a98f563f22250c7ab1349127e3d589c689331eac489448d8f56249a243c7ab118912163d5890a89031eac4f2447f8f56297223ec7ab12dd11ee3d58a6e88ef1eac56a44758f56282a238c7ab13f511b63d5894c88d31eac57244678f562802232c7ab11f9117e3d589ca889f1eac57844438f56280a21fc7ab158d10ce3d58afa885b1eac4e9442b8f5624b2212c7ab15fd106e3d58a6888331eac48c44158f5629aa209c7ab126110163d58ad088071eac50744018f562b4a1fec7ab14d90fce3d5892887ab1eac50343c78f56298a1bbc7ab15c50dce3d58af886db1eac4a043558f56264a1a2c7ab142d0cc63d588e0864f1eac4ae43058f562482180c7ab14090bbe3d58ab485bf1eac4dd42a58f562a8a112c7ab1561072e3d58aaa83831eac53f41458f5625fa082c7ab13e903863d58898812f1eac332408181a23b2c73a4059828a05d47a593be809f1ea49398cdc804b013c01284e320ae19fc5e081a307e5013e1ab80252226138c82b867f2892142491c82e305be016402783570cfe138c82b80250a1248e416a82df01c2444c79385b10b66168c8de869f088604140e0809708ae0202082c16b04fe39d204bc1a3038205d476280970fce041411241c18152061202cc67f09c6415c284923901c23c9c2d885b30b4646f40b68179012e013c5a28443081e3afc243840d03822eda027c7ab0a12415c1ea83c70866026c0258e41181e0d12012c7ab009e46f402c81cb156227c419c80248397013c02c84e3237a4ca44db81cb02ea0a94187863b1bd1072e0278f27237a072c13fc0df0021072e02784e302f9016602c85071e4e16c427190550f561b6c71a40598a0e3c9c2d8905500b20cd42518f270b66168c8de84e303960d5c19e833911a609a400183b306022e6c13f41cb866a415c33f9329039648f40b4816b064e1e343e6837683970cd4198863f0506277c8fc837e80b30094027c347237a01644f888f90f5606648de944900b22abc283911309c6415c19a81cb14be2b7c57188a91dda503c0278ebf131e41e456d41cba37a016452881990b410166a2481cb00b20d5a0e5c3350332072c17788ed11a603ac48842efa24e1d5c36f85330a86226a0e5c7ab125a2b9450585a114dd01663d591bd06aa3c9c0bc842d0946141c88985e309c6415c33f83350332072c1828269224e000c3ad875901be0ecc60987430f961eec1a6805905de101c156864d1bd23c8c44b830312b10c163d5892711de238477683990609072e88982e109c6415c33f846109e20cd40cc8653113620243ae912700b21e3461e881f11aa0dcc46e40598f56444c79385b30b46142425191bd0cfe1a7c19a8199233a11b423a81790c9e016433283fd06aa192c0e5824904c60db45578eed11d625aca0789e086db1eac776836d055a1d5c36f876687fb0d1c1ab43f3969e14221e9c335095d019e36a86d30b62530202bc7ab00ae26041e9867f07e6019c271949687e71eac49c894712fa07144bf43d38f5625fc4be8939128e118c4b8405792fa015c49c43cb8d02531a0f2c183030e03f40f243c99fee444c28743c58ca60bd42ff85c504d2000c8ba83091db233fc29c8e130fbe26cc3d38523036a11441ab43c3853222d20fbc7ab03ee0c3c6ed89a1053224ca0fbc1f722ea0eac76c8539078507de001833519fa0d846b98ddb0296447c1d583c326fa07da1e1c7ab0b0236cc7098e090d1614fc53343c189be1af49e7835d1c210eee3d58a548773057c80e43b792964db200cc4e5003103762fc807b0af603721dac4d702ad0e8e2b5901319c50e5e2398e88862b017c18a936c859b19ac1664395866e05645e7438d889a25c21c4c14925e10dde187809b119e0dda1c1ccfb1aca0624698437f861e17fc2c088cf155237aa028c50d0a12317469f814d00a10dde61b8de707f2377a1bac07900e2110a166c55f05990dc68e584df062b064418a436f841e4a4a1a8c34d00090cbe7698f5123d10cae15e832483bb476c28740298246049403a8029004e07740614329873a)))) (q (q (q (ReplayFast.packedGroup 6 0xa1403f905c832b0fec52b838520f2163a097c5fb0baa02a421b819506b2520c14d800701a90336317862b1cb1019e33887e0807b058c72d40299dfe1b7c183401187c200442fd8f9d284203343ea90132226338a008c02900223d3c1f081d700ce00f455f890f15be26dc1ce80af284249bc0ee91130a0a04ba0eec1e7047e07720f3cca11b0a1f548098e9683af00a4008806714bd00a60088029002229441f08f4f0022075c1ef81e711a6241ca7c94e483cf004405789f102b232648098d3a83af0ff420083f306e60f541ef83a11fea5392097c5a3121e297c09780af207e1fe464a8c91191a0fc4516412f957e243c52f832915bd00fe0b5816d1ce900461f080010792004403e856b07c22b5c87c9103007d00460979421034a075c0b6801083af068c0d283e1000204bc9378505284216cc2d1868107921a7c15489d51d9a009c0f3820503ae091a102c1550c7e08120f3c3e100020f241548ecd004e1a7c097868113aa055431f81a3034a49bc282942102f2079c102d1751c2a3ce417541e78b66168c12481d791062852097c3e100020f2406686d1052e09540b681a5002305ac0088e74819b0f8412a82970c8a05b40b487cd119e2982033c4e100cd028e9e8802901e200042cf834701460a7428740a384ae00a41a38005067a03c40ad81250b3e000402a81d707920b8457e81a50a0a09bc051800304d209ac097824523a23c2c2b68321053e343c62f8cb3188232c40668e36825f05ac99b881d035e22fa051c1d7034a09bc282825700520d1c002833d01e2056c092859f043a00041e48afd0d3e45d41168ed925d209cc0f3820508a204bc0b580a3047640741bc863f20ee0dfa097c97d05c209341f385db059634746588e3f1c6e390c066c12f019909be1a385a30d9a39740b5801119d5075e01480f100020ddc28540f19e8e3c9c1f084e3004a0b3c199402980523d1c27188f914a202bc55789b705f637a45fb8cae80534f8401489b714f6294447c81d7154d00f655f890f14be075c56f402984ae015457e85fd21d200a44db803d01e2155c1cc8a7b0096294447c867b0a4903c64db8bc5068e167c0788267835e012a078c0f112d6261c08a8c57015e230a078c33d05ee321c6ea81a3061900f62fe90e900aa2bf434f81550686228499d8ef1018603c4785803c84af4f4402a82670da216cc864830f04ad099e13782670a16143c3668089068e0a764ce8375272a0b9a133c26f0666444c14e8aaf136e0ff4200826707e50a7602a826f073e1b3c2829113034a0ccc88a819915fa022414e822d00061524134848509d209a408a833108422f3214ec3ab0006157c2a4829d059a2e04134848c853b121423b829d093d0eae974917504e60eac102845109ee3794641904705a211fa1cfc6cd06ef167c1a3817d272a1422199c0250d5509be02a8afd04de3c9c2718025059f056c1a38ed101021622137c49300022abc4db83fd08020fcc1bb84b7022a02bc16782fb212e208c2fe878f07321d0484e40558cfe1a0402a826f0d960ccc285908f0a1a2c84034433384de0ccc34086cb054e0c3c4678de88667191480e42cf936e0fcc1fe81d706e50b3621684330856075c23d42978e3e01f2137c64521e5095603e91150551078e6ed91d91a1501560b2805504aa09bc34081e3092a26e2137ce3d0d96383212ac67f094d015602a81e30d0219fc322901d09563ca2128c3430035015602a86810c86094412a84d709a6026c836804a84ab0d0c14c943e84a31b2c322906880ab094436586810cfe191402a84ab043a0cca02ac25504a21b2c340867d0c8a366474d805504af13dc6ed425584a21b2c340937f061d09460f186810c6e068408a8d9700c2346a0f1c1e304a22a5c340867f137e0bec33e8ac30b221b24481829d03a62b1443c839f1b5e0c3c9be83411d3a006a128c69f0cfe19f416786cb0d920b342ea88790122391c128848511ca3bb42e08347067a04f445e42518cfe1a0416786cb0d3e1b2433e82cd0baa024443c8e47073e36dc1ec825104de098c12a8eed086e145c50c82571382101456782fb015e320c14b830f21020cd400d4257815e328429f8cb084ab29640e989a884a31a0433e867f0cce000c1ac947b143215646db825704aa09445a08b3d078a127c0e98404878b173437787d10f861eec40283c51f862fe456743c5938a194c72b83610d190e7ea308e9929150b3633f867d0d0216a42cc839f093e27044e186530b8a4f2413482cd078a24ea1cfc2fb053a296c56680af03a60e7a14ec2fb1a9a0a742028ac926022e1c4c245a98cfe19f434082cf0d96121446589051212241c32982fb0002171416693cd0a16098c3f9817d0dbe0cd4926459988ee271455785bf1a9225f21cfc39f1b5e365464142cf8d0219fc9bf830f0b5a376a0f1c6810cfa19fc1678681061e19fc2cc849f08ee0bec33e840509e206846b292a5090a078c0e98dae8b3316a433f85c1021e166450c45c1868e00122d4c6810cfa19fc167c283059e127c99b8b87286a17040a989b3137a4cfc50c42cf86860b3c0d084f10b5211dc202848505f6074c6ab92a5210e420429d8daa8b5316a450c85c1a6fe1b2404445bf959e24245578b8703fa2b2a2d4c343000a135c1a182cf034213c42d4865321360bec401880710121eec370875d2146) (ReplayFast.packedGroup 6 0x107c717408b81aa4782036c279060640541b5925d054101762d885bd0d0e124424584a31f9e0e9c51940599012205c738402d802e42a4404875d04bd007612882a72195005e00e80170095006e10e86a3039a06cc0e1840c802f005c016801b0b3e06bc062402d802e0cd401693290036167c72d815300b221a400e804b0d46017425e844b089a0734540402d8036005c00e833d005a012c4c0859f266e2e1c5148aa502a64cfa02cc33d130100b600d80170b3e0074351833d00aa028c2fd91bd0baa0d2c0488709061e00b40368de709aa016445b406d867a25f409d8ffb0b5901666f38c8309aa02bc4a7402d861e26444b29039117d006e00d801d098e0cd419e8017003a006c016805900da25f44aa895312be194c334861f20a61ecc0e78585143218cc0a9873d12b6088480e8289126a022ca2a813b17b225640e988b680db005c00e802d0d460a0c99b937f02ca0ee4036808c80b3005c00e802d00b24cdc0b284d7011a0a0c1dc937f0d4601b6639806d054e400a036c15512ee0b4c036408d96b605a407c4059805a006c00e833d011a0074025833d12fa194c7ff87fd1e36005c0718e5a805b0cf4016801d0036023400b83352652016457683c3053204ec0d4893681c7054c7ac4059802e00b419a93290036007419e8059203a09d40718b5d01fe24f2071c017067a25f4329833526520c3c00d86a301c6255445b894f1fe602bc4ad85fb0baa024464140e3867a25f4329801d0036023400b833526523ffc40188070dc2038c07f8e83126d03fe19e8017066a4ca44be8653003a006c0468fff1006038c3dd873d0cde0b1485181d10ab21e7c07f81d3117503fe19e897d0ca63ffc40386e11d0625a2071c7bb0e7a24fc460866f058a428c0e881d30ab21e7c4cb4059867a00b44be8653003a006c046815300b2420c00d809a80b3005c00e80fe805b005c19a932902b6015400d801d0506228499b937f056a0ee4206815310e20ef426381650696016200dc017066a04bc141821d0bc2056c04487d307723c742d881c9038600b400d80550f3a22841bd91f0803708743e981c9011216c478e93f3115a3d2c00d827301c64152097c10f002d023612084d509ae2632045cee50e2a255c49a85c90edd01fe1388f7080c345dc0be4059802e2e1c02a88a108964f4400e8ef922023bc403f8059136e26cc000865919e626f425e8a1880b3007402c8061143212f432c8a7680ff02240548eaa80c32af455f890103fa2aea02cc01d002e145490487a50e3643aa00ec3d3002f005c0b2852d0672016400e8ee509a6026c4f984f9025e336a02cc33900b227da00ec0610095005e19a852d00b2018400b94f502aa099c054939f027e2eb416e8039021616e40c2898905ae1a1c2778e10802f14b419a889300c2016400b807f0115005e030852d066a023400e801704ce03e674f8d92802f13e42f080a9002e0a6a046c05900060d841ae8dda803b01642968061003a022e13394f4803b0cd444984f90bc202a428f82d905ba005c10d801d039207fc106835b0dce46b42a9850501f212240fb407f8baa02a421b82c880c301fc04580590a5a0ce432989f700c204cc0b294030656026c4f38fff0e660232099c6690ca627740bd809b217e13e4097c5c913d9018602c833913ee19a404585d50bfe0cd40308165076a02a41f2906f11a605744ee83a902a623da030c059067227dc045852d0656279c04688130e8601844f685390ab215dc4f7880113b902367f489dc80c30ce4045852d06561aa402c89f7066a02344d182fb06b601840f1408d8cd20a040978873011904be2ea86a10ab215744f785f917da1a14a1b845b08ba15440ed875f0aaa1532046d2ff11a5022e19c89f100fe0164296833913ee20f416d876a80ff0ce44f940658d4222b40994061934604544f34059811a065429681bf066a075c03f809b09ae016415e84b880b319fc2ea85fb0d3e055451d806111f622b422c845700ca1d7c02c81310306022c1f640618d3e0d5c048881b00c2341a046c52d032a06fc19c833503ae17542fd80a90436023444784b913e6012c2fd808d111e04ba0ebc07f02c906fe03f8165037e167404d41bf80fe14b419c84f90b1e05940df8d1904fa279a0dfc335067214b403f819511a602a427c804b13ce41bc9a1843504b64bac5db89dd111e02bc1ab80f72946268a097c1550bf6023455084d3025d023622c839b011904be27c88d30ba617ec143839b0262087c39a89ef1346475c4f6408189a6012a03fc12f0672234c008807f066a17ec04086cd037e32ba097c3350a5a0ce4097809b00220d5c0ec88ad05021a0403f8f272372075c2ea843d0a2601ec30d861507ae0f442878c3d046621620ebc9fd13f23fec557412f8a5a0cd4097819580fe0ce44f8412f8bc202a410d85c3025d01fe03f841d0a5a0ce419a81950136075c0b2842313b9075e2f080a904361a7c0aa80110a3e3c9c3738001021614240c286cb1311065603f83390842277203fc52d067201fc04d84f90b1e14b419c807f01360cd42f080a90436234c2e2940b0fbe1f6c3d38777032a012c84a89dc832b13e44f6906f2686170c28d9429207e0e141e68bb702ca165c98691a3010a293a03fc52d0b8a17fc19c833511a6502c3ee87730dbe06540258543200205942e18699298a)) (q (ReplayFast.packedGroup 6 0x74e9af8018839f2df400c41cd96f600620e4cb0d0031071e4488018838753b400c41bf86b200620decf11003106ee8de801883734dd400c41b7a9d600620d9d387003106c6a428018835717fc2744195933e00620c8d1e1003106163f780188307184400c417da2d600620bdd1bf003105d62ff910282bb3e7400c41579f3200620a6cf2b003104ee2bb8018826b15ec00c41298af20062090c60f0031047e3068018821317ec00c41078bf20062078c5d5003103662e98018814710dc00c409988760062047c6170031022e30a80188113187400c403781160d62010c03722ea02240108019014645dc8c6834701f210640d083310852362201bc535068e001401080a3011200dc04c80210146022400c8d931a5623a47194089a7a2028c1a3810f0112056c78f808f1d960a0c43886cd22ee1622047c02126fe4ca45d2801901b206840478487117e22e42e2801709a60e2a06cc01101f21062047c0190342023c46691710931023e00c846509a6538401688c680c3108c20b402180c2008405180d880c3028c0b240218506028c01093d506824cdc25593df09ce023c030858881db005c19f402181e24f4402a802102aa228414183430862057c15a840c80434f4400c830f01b22bb40768107015e320c05b80b9202601bc010811f0705041e20d930112cd03b688991771906000c057833a81b34f44187801901b2444c7aa917700064aec4b68de3021e266a06cd3d1061e06841a38d65000a005c27b40d5802e048200dc3410035013e02780f681a7131404a40cf83221122060ccb518a1006606780c10032089455980d301464f440b289b700521d5c31d8fb281a7030455980cf003208944f8812102ca034ca5d8a7b21320ac455740d3911a006415f88f914a22f0c13040c1803212cc11280171fda27c404e8157018214dc2cf81648183089400c801716f2294204ec3ef09aa031202cc5d9038e15d200cc225155e006402c8a7b013a118c4f8409d8096016400c8a7b044a02740b293df014625ec0dd8ab2813b089400b8005068625ec87e873904bd00660258059044a0afc1928165013a00644bd80d30059027611282bf064a059400b8ab3013a2aba02cc2250182012c4db82bd12f6005ca248ab307822f4402c875d036d034ea1483b48183012c4db80d315664f4455980d5044a05945e889f1002e294447c86b10e8a055c0a983e50bc202a483791ed1cf60ea40608519088e1b3491f856a81ab2acc53d84e120ae294447c8aa7015e0e740f7934520260eb464f40d394f6089400b8aaf000a3c9440786df1cae055c06989f1104e0d344bd40d38682043a067c017044901a62c4901300d1031e0679013018e1622067c069018f0b546f440c18bc2337c33b840e8163002c00240638a3a1afa029c949117e260c4b28d451329010e6448e0e806332e4660402b802e0d42005c00b1d96001a005c00b1ae60d8c6ed803102aa2f9c2b585211c21002e19a8007006205a41598cd302d630ec7078295002e002c278864b0056026c1fb83f91c160f34703402b9c1e0fbc2988e0d026a38ac084400b805605a40058cd302d630ec707800701be00c419a8e9d0472131c6ed88931a160fbc5d494db0e0e473464c402b8056001c018816919a605ac61d8e0f01be0a5400b84b30a362fac706813502121c1c38586f90ea6305426d84d91c160fbc2788230805705a40188335005615ba018c1df0017005c19a937f0016376c8e084f680170bd419a91c10b21001e0218c3b066a33f46b98017000e384427885051c1e0b0470540078006010c61d80c7006204a419a8cfd1ae6001c706814b1d3a34240698e0b05c2326406086f70de61bf437a86ff0f0e384402980ed00c60d4c1258cd30016342a031cbe703e207e40f58da31c2636cc417854b230e06c423c4053877e000c0638031016209a41328bfb085e092c02983f71a2d010e094833519fa35cc0a5806301aa055414a833519fa35cc0948003002e13c406c80071c1a052c5f3817519a605ac09a8e0f1a76041c074870b0ea6137470885210a0a342c7058043019e0fc492a8e0703f218e470940d5802e0514094833519fa35cc00b833702ea03540b581ab065a0412094c1bd1bb502ce00b910a80f310a4211834480e315ac92d807c804b00940084007800e42242818e10800f001c0bd835c800f01c484485030a0e05340be80df000e13cc1058b672422447c9bf933705a60b5c80591751f3200147768c0f027501c60a68071069a3ce2038c14d030a0804103807102f6060c84485070c3a06541a38179025201e42d585bb01660d7450a8e0b1c1e30ec5fd83f711bd01e6844817b030608041a381790a0e01c403c815d0c3a12742ed911306ba384c5fd855a832b01c403c819482bb060c0ae807900e208041a6830f0d0a154c0cac5a30b6605e424e4185869a0c5a0c1d0890a0e0f5c003820f25220dbc12783ff055631dc111920719be0ba42c586850bb609242dd90ce82f705ec8448011004a0bb434f85030306082c10392df0d9e18dc3228643057624720c1d08900220094281864b079e484488f86810d9e147c0dc417b82ba422403c8011004a0534256415da112192c1a69210827f3d2c30e413b802e1052099c53b02c904be29a804a81ff05b400240f9802e001206ac1f30009024614591b8811b) (ReplayFast.packedGroup 6 0x394018c1630033017c272810900325084018911522260aa2018c1650212508402f84e500822194671401980ea017c272816500320ed40d080170aca201c37084fd1b7613ea00cc07300be1b2c02d805f09ca04cc00c8de502ca1334260803105de0104181823108fa0234193407380be1b2c02d816500be18f4272869f00e6059403f89d5014101d608480d907ca0ea200cc07502125084169868100b6059400c807380823fdc0fa40198212052c68491411d3a4a9400c8073160a07f42da8556814350cc6898d43222650c203fc533014101d603f81e1295e4df48a8807480ff016c0b2937d223e3a74220869c80eb0594020cc6d0082017c272805b24e6031402f84e502120b8c09180a700ea3edc03f40418082116c11e404198da017c27280cd0f52042406180a724e6016c1d6817f253a0684205804101ba36046af8d53197e31ac6918d791b1607b407483b1232a1bb426b80ad0a45037669490c111e1033602f84e524e6016c062cc250a7634a400b81a10d623b7468040a780b61a72050cd291a0206a4478405f8092017c05080dd02120d5c05340c38cfa030a053c6d70b0630b443285b68143017c02d84c9099647b475c845d07d63b340b2928d183e14cc6a08d11031e3292041c7cd01c9017e02f816d254a020c310814b22820a3a041c05f02c605840b68169268a1a4c072407f832a335a02fc16518fa016e0849423094d0156113823b030d00c6765803080931a040a6403d828605540a7805f05ca2c1a018cfd103c5007e17183151772025a00dc01f266e0d1c10e801b00424b641538238803700c401e821d068e007c75b815b00364ac414a831900aa001407687510df21d3c3828031266e2eb402d900b0092037c115405b80b6000c5f48c231162309a024ccb50142063200dc01f266e4f7c1a3815f0e4604340b4821d1d6e0d7c00d804880ab007c99b815f27be0d1c02a872302d208e202ac347003e04f410e8031266e057c9ef8eb702aa056c351835f0222006c77c8381043e00f4208809a807b02a404d4031803e08741a38eb706be007c99b815f27be08741a38eb7052a056c351801b03b222b487c803d014e05bc0b580d100f62d6c05e89cd075e08cc1698ef900aa00140188a39000607ac1368365020633ba02ac13d09de305c237878101960d941f88d86807b007c9ef933702be006c1a388ad007a01263a584ef046900f61a3801f03b24cdc0af801b07de4f7c10e8eb702b61a8c0b480bd1df200f461e81e7068e06941158505009100f609e8c3c803f08741a3801f00fe03c4087815b001e04c408492d900aa14d4467830f010600f40dd814d1906049467d8387031e068c2828d3103d2022c1be816b07a20b4414840839f9a04c201ec00f043a0d1c96c830f119e007c078813100fe043c09780831f9a320c01e80c5015e0cc40d0841f1aca08c46f140c5868a13446f3403d883202bc20d400f807a0334087800f022e0bbc00b80c513c61592007c10f0136038c066801f001e4e44322851d119e19a420386bf10221cf43dd868d0ab20b7c0a280e11d6614bc0e8815681c30b7c0a284651d6629e40e881b30395003e07180cd0cd200f40878289203a054c02583dd01c212ec4078eff23d2070400783ba81c70334203803d030a173402584d521c503361a48083868e01ac0c285350096295c26a87fd1e36020c14480e32039020e467830f002e375200fc3470326051c0c2813905de20dc40887bb0cd2064ca6785c7004214d425481390bce020c0878113040a0f7472d815305de20dc4078eff097e03347ac801f10261f2c3bd86010402094c00784848227171c177883710261f2c2f385270c0d020e17781390326195c467922f119e04e404181930ae2159c334865709e220dc40887370e7a1eec34782df04ee43b45ec82c7167e126c08987971f161c9459882a2827300840c984251cb6104c1818269000605d48058f39033a320a041c10f0a6a020c010834f089e10a409c929b1c65020e087809b02ca043c29a84c70105064e0a2834701f10616087809a81c3043c144943521fe038408bc57f05dd0386144943521fe011c0628f02808f435c2a2400f888a026c15f846507be054c25f862b2876205438c88130ef6114c317828d08c2064ca3f80af212a066c023819707ea045c42287110426085c070800e829f0554101805e81cb077c00240dd80aa00840a6401581e2005406e40bb829e4bac1878589017606140b184ee8177053c975856b061e0b4c51c85890a02026405180f1048213bca038e6702120e94098875f01ca02ec00280170192012a05dc52b05c205c40b98243006232d41138003072207ac05d86ec848313841ae414f8a1e4a440a78f39011108fe13c865b002e0bf2010c5ff004104fe2ff9176803304fc00c4037806e00620f4c1e9003108e6128801880ff01fc00c401d803a0062116c3cb003108962ff827e81bb037400c405180a2006209ec13d003107860f08018826304c400c40bf817e0062111d40100310886a6c8018802b005400c421f90f20062107c38f003108362ff822c8417500c00c42078b9e0062102c5ff0abd08062ff854883ff3c8400c41fd8ee200620fcc60b003107de69f801883e7213400c41f18afa00620f3c5ff1a55078e62e801883bb17fc29441dba8f600620ebcc050031))) (q (q (ReplayFast.packedGroup 6 0x13e0268030807b013c030803c809f013494d804f0136171ca13806506ae01cc5f18c010832097424c406587b60f741e3406189c2007a02ec337002e023202ac3011076100a027c07903b900fe20e906f007d013615f8010807f00640b284290135008e26f801e8007008c00d803f005e009c027801f09be2b5c2629273009a143c00d86a1005e090400182f8809f00fc00f801b048215aa026c03f0036007c12080708007376c1b38003023e015201fc023003e137c1e485011d0a013401f900915d10136011801f01a2137c73e8e8503ae4024a47807a807f050c25692c107ae07da01bc335095e077a013c35d00f9009600d835c8047006c0118025003e141426f84e1034a068c0f8808903ee3b2c1ae92c305510096011801f0a0a137c27086a1004a068c09580d102f200140ef80db06ba0aa2012ce731f0a1332011c16302da007c12080b0803f14d4708835d003e146c0178afd004a07bc000807f298a05ac002821b03bd007e011850b1e8a146c1928371012e115402e91cb004e033c350801f1c21008e28d80230a1a459c2c4851b004e4db4285401180c2004c01b802f004200441ab8681009a069401f808503b2016c115876511a500fe01781ef237205ac112803e809b0044017802106ae0134270809f00ca01a2026c011005e00841ab804d000201d41e4850b111e013c041404d805e008401ec03d020900de0308013005e0084008804d006e0d5c1a6808500ea138c01e80c7060611b203ac085005e008415782ad006e00042b1805b0a16143c5c088d313de0324134843900e902160178021055e0ab401b8025034a158c02d8b8111a627bc1348075841a000a030c013005e03e402680370b8a005c010834d00d61ab440287cb00c2138c01e905711a64f2c4f74061802e004c01785c501f20d3403586ad10121d743fe88050f9600840268037000201840cc850f083a502c02d88d280c3449c1b588d30606125c45f404d805e16bc03f83710001004e009804b009a059401d81a107761684232404d82ca004c01d80d50095004e01d804d024e059400c831903be0014009856909ca01d400c8d2900c223c203acd8f22f21884717906f1bca021418182fe809b006409381650ad20134272802b0a76363c8bc8e2f00ea10a483783448077024400c8127004205942b4804d09ca34646c791791c5e41bc01d4091811a005c0b2809101261d5c014804a8127005c0d0836b00360402048c01b011a05944f9808101661ff478d804b13462774104888e811b006c0824085883a41bc4cc408381fa31b203fc1ef09c205b42854075884638ba030c0850b2616342ca8269015e4294398806080e7110c233848111a6108c1348085212a16543bf86e32149017e10284990fda0d5202dc03d00b6012c1dd81c11786119202dc04b006e00f40758a47089a0ac201ec0370d3e012c0ac805b00220094271850b00d200f4203805f0b8a4104075896080bf056423290b70775016e025816501aa016c2118465212a1de477f8e6d0a9d016e0b280d5077500de01082ef057227ca017c01b005d00d60518207036d00be01781bb0032042401a85030a0a00dc0d281a300be03c400a808b0ab2016a02fc1a5034601cc07880150116156402f804a80e703c400a808b0ab2005c29e405f8bde046c29e4041826a04a403d402f805e0104084805f18aa076a02fc035005e01040c0817f01a2004436581bb0032042434f855918aa06fc11781d31fae02646c18c6d024a0b8c2ab8a3d00b7012c0d7853c8093143c1db8c6c808300bc0dd927318da06ec7658ff70a1e0524020402f806a0064024816f005e143c34f81bd1cce034c00881710536024c0c181bb0d961a7c0f28ce8809300d400c8e67005e01240de80d302121a7c02a81da8093004401a86cb0d3e0064084802f0a1e048451d81bd02aa18fc39081bb039e143c73380d303f2024c0b380ef01320d5c05d8b1e805f006400880350d96042434f805b005e399c8a7817d147500be0248035005e061c0dd80191cce1404084869f0442025411380be80b7012401a850102121a7c0fb8055011100be024803500221b2c00c869f02e62bbc18f80fb02aa006400885010376494461486cb00b630ac04b817b005e0d5a02dc019037602fa024c01902de05c414d869f021203c44da404183ae12b201ac04900630d5c008401982121a7c00c8011237202440dd84e1045a18dc3228643006a142c73e8e85035a07bc847934501ce143480483891902032c23788cf056e026c0b98030806b042400c91b90c86191431b822d03de05a40b687cd15fa1384008869f119e077c48e8dd680630fe460c40198082017c02d9141003205b427291c3254a05a4018810900e600d43688645010501ce020805f003205b401884c300e6039202dc0410032017c0b68169098601d403f82b70c8a016c0ae407f8062077c00c80ff008101d65828e9c80b7010400c805f02da05ac07881690062130c084869f06ae074c0ed80bd0462356c0f9404180be0064272805b021207d4975804128420a5a020c05b00be00640fa84e50986042434f804121f212ac5858cd7099e025a020c01900b607d49758165008205cc0b88f05284a13d40604073911e0d5a020c05b00be139400c84c300620594020888f01ee07d4975835701e6212400b853a8083) (ReplayFast.packedGroup 6 0x393400a400d8002004400381a3001a25f400781bd013600643348017217a395a00cc007001a00b200ac669221e001c3b188b8801f001c0a2800d8022002c0d1810d0616054408c828117124f0c4568077001a00dc285400d800200440018223038e028c02c8173176e39ea005c0010022002c0d1802104720112005c02b0041002600d8056800f017400c8011000e007c014809b0012062c01840098022026c003801f00520a540048279001613542e6882101ea1ff44888669238d002e0088007003e00a401e81168013006c004803d08e9002600880290136001c00f818a800f0044000801b01e2002c14a81cd003200240d185050a060054044808b04c63ce42f1800d00c200e401d800704f20bc2004c0190012003a00cc0a9005d003e0008011006200a4027809a801300a4004802f008200a400c81168013000400880f1001600a405480d1008600fc0308107011e08a411b811700460024007817680c3026c014801b00c2196c26a85cd00c620c4033892480c70004008800313fd018600d847508562d642194043815200a4020c03d0002004404d84d50b9a513c8c9800311cd00f6334801b00c620444078e6d020a000400880290cd21a5c13c885327f20c4c18e84b500061262006c03d001900fe2f98b90805f0044000800b014646140c84029803601a2010c8cf061e00fc6ed40198002000c008400b803200bc00880190082008c14a802108d2006c23a800b1fd9008600d80110032010401180210e9227fa010c01700c200662ac801900622f5c3f88e4d21fe00c200cc559003219a45eb823f0fe23934887801b11a5006600880410046012c14a80430002156409d8021003619ac014829300310106008800100820146105800280830044020829500a2068c01b926d0b0e29f2028c037052a000400881b100d901060008011052a11840288003006e0104036c50d0726142c9488fc480830044000846100a2000c01b809b052a068c0d2926d008237a48c383031c5201b42a3847a80db196c7fc804a8093000400886a3014603649ff84af02c641b406881790c7a190c024405f8002017c008405180220004051846120aa41bc01b805080d7101c1774069807a383a032c3df1a9501867f689f2808f011c018401d8002007202fc0370371016e25984b10381014e008800100a6026c27c81c280a7014c0c580558036012c018810507ba056486d84bf0cc21192029c01100a6000400140538002082a027c0030315001e00381a6809b001c029401d800e0072022c007026d010e0038322807f001c1af403d800e0d7201dc007125d00e60038a0c806f001c2774031800e0d22017c007156d00b600389808053001c4fb4025800e2a02010c0071559006600388fe8023001c00c801109da00849ef82bd06b60094889802902da02c2014c00709da4b14154848309810096003801109da006401093df057a0d6c7f381648043006c0038025004200440b2802706ba02dc7fb83a3072e021a013c007004d00960038021002200640b2816302c20d7405c80710085008600c802102c605b40724021800e0064000942f046200840bc92c50b020fa49c681f6804300dc0024019800e13ac008ce11001f0094003c00708ca001c1dd80010032012c00d81050f9e00040178164800f000401781650002006404080070022003c1078343013604f420f80171be9003e007800100320204010897c8023001c18c8001003202040178a53002e02cc404875d1a5e00ea003c00714a6001c4ee81c50021001e0078006804300b4008400f801e005c01487571a5e0042007c0010032012a003c0010032012c06b89f2800300040038017001e01ac052400f8056001e00380010d7a003c010833500620bbc41b8813101e205c3978e6d0eba00e423693b90a2100e641b88170eba203c73688110e6e15cc2b3830306d209a446986571f5e0c6c036821922c21c1a018c2ef106e20443dd8bd70289008600080070d7a003c072400b92fa0cdc23a400785de00041a68005107a008400382f5069a0b7c5ba82a4800f0004010834d000a20f441b88130f96001c16f82a5050213e427f809b04c62172003c00100420d34002883d106e204c397801b02aa1af42ac83090a7222b402a835d060a180c0038ddb00162f9c05581fb07660bca010c01b057e1502000c03900220afc010803100020d3400281270072004415f802106ae35cc09f800680730d24015800080670d3445640138d0e008c0aa859f00260b7441a810b0239000601c8011003600f413d80010b8a005c01f865b22de436441482f722e2410499288030e761d5c48f819b033e0624108859b04321cdc1b48033058643dc42b826304d6011433c81b50ac207544d68af70e4e026c21386dc807f004415f8056800300e4008803d057e006c000803f00ae004417b8337261210640d08fb3072a017c3ac94290e7a0bdc98490fd090900fe04f805a807b00e400d81050022251c6a488d28073006c12c89f680270d3445681d9007100061a4804d009e4a6c0278013007a00fc00081331c5d004e025803d002611c4027809b04ba10fa009c04f00260184469827b0cf6113404d83dd022a0564a7281410e521e9439d8a9c80c3026c027806107ba01942218159065d01962e38429091e401a030c5eb0942117c10a81ab0621)) (q (ReplayFast.packedGroup 3 0x3e008800101b2028ca41816d02e606c428781ff0812169c23583e303ee453c2d2400d800e004400080550136011c40887bb05de0034007836d00d6233c18790a31bb615640e48190801f003400e8044801b015404d800b000e051400980108017012c003800b00624d8c02f809b00b61b0c40781451dfe014c7e9400b8016017c04d400b802e027409680248007001c001800b00660512001c00100220034007801f0a02005c25281a300de000c002804901b2520c11180b502e6009a007c00b0066001c0168011000e003c04d800d002e052425281a300363b740a9804d071a01944b0400f800e25f400b8e570ffa) (q (ReplayFast.packedGroup 1 0xe0068017000a0d34003800900020044051800d002e002c0018005001e004c0d28179230a00d2009c0110002036405194830362143c23980b918d9) (ReplayFast.packedGroup 0 0x801100a2003400b8351000e0034001809b0b9a062c4be8cdb0059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28766 : (runProg 6 (evenMask 217) (s28766,get4 s28766 0) p28766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h87 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28766 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),Z5564,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1962,(R Z6674 u110 110),Z1962,Z1962⟩,⟨Z2878,(R Z7766 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4564 u42 42) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1265 121),(R (R Z5760 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,(R Z6989 u47 47),Z2233,Z2233⟩,(R u121 Z3038 121)⟩,⟨⟨Z440,(R Z5277 u87 87),Z440,Z440⟩,⟨(R u32 Z1405 32),Z5954,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2485,(R Z7254 u47 47),Z2485,Z2485⟩,Z3412⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5381 u42 42) u106 106),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1703 65),Z6270,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2713 u124 124),Z7469,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4210 u87 87) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R Z5667 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2033,Z6742,Z2033,Z2033⟩,⟨(R u57 Z2914 57),(R (R Z7817 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z4586 u42 42) u106 106),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1311,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1311,Z1311⟩,⟨(R Z2268 u42 42),(R (R Z7021 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z541 u79 79),(R Z5301 u87 87),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1472,(R (R Z6026 u64 64) u128 128),Z1472,Z1472⟩,⟨Z2581,Z7299,Z2581,Z2581⟩,Z3491⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5415 u124 124),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1789,(R (R Z6348 u64 64) u128 128),Z1789,Z1789⟩,⟨(R u53 Z2736 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4298,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1121 86),(R Z5699 u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2078 u103 103),(R (R Z6873 u64 64) u128 128),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2936 121),(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z5201 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1349,Z5794,Z1349,Z1349⟩,⟨Z2332,(R (R Z7081 u64 64) u128 128),Z2332,Z2332⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u68 Z580 68),Z5325,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u86 Z1531 86),(R (R Z6099 u64 64) u128 128),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2634,(R Z7389 u47 47),Z2634,Z2634⟩,Z3579⟩,⟨⟨Z894,Z5476,Z894,Z894⟩,⟨(R u4 Z1837 4),Z6470,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R (R Z7651 u64 64) u128 128),Z2753,Z2753⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4474 u42 42) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1155 u31 31),(R (R Z5729 u103 103) u124 124),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2189,(R Z6928 u110 110),Z2189,Z2189⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z378 68),(R Z5256 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1381,Z5830,Z1381,Z1381⟩,⟨Z2430,(R Z7184 u110 110),Z2430,Z2430⟩,Z3337⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1617 32),Z6178,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2672,(R Z7441 u47 47),Z2672,Z2672⟩,Z3633⟩,⟨⟨Z967,(R Z5538 u103 103),Z967,Z967⟩,⟨(R u53 Z1888 53),(R (R Z6568 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7717 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),Z5583,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1972 u110 110),(R (R (R Z6698 u64 64) u110 110) u128 128),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2885 u64 64),(R (R (R Z7781 u31 31) u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4570 u42 42) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1274 121),(R (R Z5764 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,(R Z6998 u47 47),Z2237,Z2237⟩,Z3072⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5282 u87 87) u124 124),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1422,Z5970,Z1422,Z1422⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z7262 u31 31) u47 47),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3418⟩,⟨⟨(R u15 Z706 15),(R Z5387 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1734 u42 42),Z6298,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2717 u124 124),(R (R Z7478 u64 64) u128 128),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4234 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1105 86),(R (R Z5671 u42 42) u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2044,Z6781,Z2044,Z2044⟩,⟨(R u57 Z2920 57),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4635,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1319,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1319,Z1319⟩,⟨(R Z2290 u106 106),(R (R Z7031 u47 47) u110 110),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3178⟩,⟨⟨(R u4 Z548 4),(R Z5308 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1487,Z6042,Z1487,Z1487⟩,⟨Z2599,(R (R Z7306 u64 64) u128 128),Z2599,Z2599⟩,Z3505⟩,⟨⟨(R u1 Z814 1),(R Z5455 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z6374,Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4332 u42 42) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1125 86),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2082,(R (R Z6883 u64 64) u128 128),Z2082,Z2082⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5212 u42 42) u87 87) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1366 u31 31),Z5802,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2344 u110 110),(R Z7119 u31 31),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3255⟩,⟨⟨(R u68 Z587 68),Z5332,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u86 Z1535 86),Z6114,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2646,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2646,Z2646⟩,Z3594⟩,⟨⟨(R u86 Z901 86),(R Z5485 u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1853 68),(R (R Z6492 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1191 32),(R Z5736 u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2215 u47 47),Z6940,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z5261 u87 87) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5838,Z1388,Z1388⟩,⟨(R Z2450 u79 79),Z7197,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3352⟩,⟨⟨(R u78 Z679 78),(R Z5368 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6194,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2678,(R Z7449 u110 110),Z2678,Z2678⟩,Z3642⟩,⟨⟨(R u4 Z973 4),(R (R Z5543 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),Z6602,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2809 53),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R (R Z5653 u42 42) u103 103) u106 106),Z1023,Z1023⟩,⟨(R Z1976 u110 110),(R (R Z6710 u64 64) u128 128),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2901,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4576 u42 42) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),(R (R Z5768 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,(R Z7003 u31 31),Z2241,Z2241⟩,(R Z3077 u64 64)⟩,⟨⟨Z493,(R (R Z5289 u87 87) u124 124),Z493,Z493⟩,⟨(R (R Z1443 u96 96) u124 124),Z5986,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7284 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3427⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5394 u124 124),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R Z1760 u106 106),Z6318,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2723 53),(R (R Z7483 u47 47) u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4258,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1113 86),Z5686,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2056,Z6800,Z2056,Z2056⟩,⟨(R u57 Z2927 57),(R (R Z7837 u47 47) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z304,Z4714,Z304,Z304⟩,⟨Z1330,(R (R Z5784 u42 42) u106 106),Z1330,Z1330⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7036 u64 64) u128 128),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z557 4),(R Z5312 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1498,Z6074,Z1498,Z1498⟩,⟨Z2606,(R (R Z7352 u64 64) u128 128),Z2606,Z2606⟩,Z3542⟩,⟨⟨(R u65 Z851 65),(R (R Z5466 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),(R (R Z6398 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R (R Z7596 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4384 u42 42) u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1130,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1130,Z1130⟩,⟨(R u57 Z2100 57),(R Z6908 u31 31),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2946⟩,⟨⟨(R u68 Z361 68),(R Z5220 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1370,Z5809,Z1370,Z1370⟩,⟨Z2350,(R (R Z7136 u64 64) u128 128),Z2350,Z2350⟩,(R Z3259 u128 128)⟩,⟨⟨Z595,(R (R Z5353 u42 42) u106 106),Z595,Z595⟩,⟨(R u78 Z1545 78),Z6130,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2660,Z7412,Z2660,Z2660⟩,Z3602⟩,⟨⟨Z917,Z5504,Z917,Z917⟩,⟨(R u68 Z1860 68),Z6514,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4530 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1224 86),(R (R Z5751 u103 103) u124 124),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2221,(R (R Z6945 u64 64) u128 128),Z2221,Z2221⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5268 u42 42) u87 87) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,Z5852,Z1392,Z1392⟩,⟨Z2454,(R Z7224 u47 47),Z2454,Z2454⟩,Z3359⟩,⟨⟨(R u78 Z684 78),(R (R Z5373 u42 42) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1659,(R Z6218 u110 110),Z1659,Z1659⟩,⟨Z2683,(R (R Z7458 u31 31) u47 47),Z2683,Z2683⟩,Z3651⟩,⟨⟨(R u4 Z982 4),(R (R Z5547 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1935,(R Z6642 u47 47),Z1935,Z1935⟩,⟨(R u53 Z2819 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3939,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),(R (R Z5663 u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2002 u47 47),(R Z6728 u47 47),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2908,(R (R Z7807 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z228,(R (R Z4581 u42 42) u106 106),Z228,Z228⟩,⟨Z1300,(R (R Z5772 u42 42) u106 106),Z1300,Z1300⟩,⟨Z2252,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2252,Z2252⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z522,(R Z5296 u87 87),Z522,Z522⟩,⟨Z1447,Z6010,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7290 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3465⟩,⟨⟨Z758,Z5399,Z758,Z758⟩,⟨Z1765,(R Z6334 u110 110),Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4276 u42 42) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1117 86),Z5693,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2071,(R (R Z6847 u64 64) u128 128),Z2071,Z2071⟩,⟨(R u121 Z2931 121),(R (R Z7843 u47 47) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z5197 u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1338,(R (R Z5788 u42 42) u106 106),Z1338,Z1338⟩,⟨(R Z2318 u47 47),(R (R Z7052 u64 64) u128 128),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z5317 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1504 32),(R Z6090 u47 47),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2610,(R (R Z7367 u31 31) u47 47),Z2610,Z2610⟩,Z3572⟩,⟨⟨(R Z885 u22 22),(R (R (R Z5470 u42 42) u106 106) u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1831 4),Z6430,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z7637,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4414,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1150 u31 31),(R Z5720 u103 103),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u121 Z2125 121),(R Z6914 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z371 68),(R Z5250 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1375,Z5822,Z1375,Z1375⟩,⟨(R (R Z2371 u14 14) u42 42),(R (R (R Z7169 u64 64) u110 110) u128 128),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,Z3317⟩,⟨⟨(R u15 Z615 15),Z5358,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6162,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2666,Z7428,Z2666,Z2666⟩,Z3616⟩,⟨⟨Z945,Z5525,Z945,Z945⟩,⟨Z1871,Z6550,Z1871,Z1871⟩,⟨(R u117 Z2785 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4558 u42 42) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),(R (R Z5756 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R (R Z6970 u64 64) u128 128),Z2226,Z2226⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5273 u42 42) u87 87) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1398,Z5864,Z1398,Z1398⟩,⟨Z2472,(R Z7245 u47 47),Z2472,Z2472⟩,Z3376⟩,⟨⟨(R u78 Z692 78),(R (R Z5377 u42 42) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1692 65),(R (R Z6232 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2698,Z7463,Z2698,Z2698⟩,Z3682⟩,⟨⟨(R u4 Z989 4),Z5555,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1942,(R Z6658 u110 110),Z1942,Z1942⟩,⟨(R u117 Z2833 117),(R (R Z7758 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),Z5570,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,(R Z6678 u47 47),Z1963,Z1963⟩,⟨(R Z2880 u64 64),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4566 u42 42) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1268 121),(R (R Z5761 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2234,(R (R Z6991 u64 64) u128 128),Z2234,Z2234⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z461 u14 14),(R Z5278 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1407 32),Z5958,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2487,(R (R Z7256 u64 64) u128 128),Z2487,Z2487⟩,Z3413⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5382,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1706,(R Z6278 u110 110),Z1706,Z1706⟩,⟨(R Z2714 u124 124),Z7472,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4214 u42 42) u87 87) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R Z5668 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2038,(R (R Z6747 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u57 Z2916 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z4588 u42 42) u106 106),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1312,(R (R Z5777 u42 42) u106 106),Z1312,Z1312⟩,⟨Z2273,(R (R Z7026 u64 64) u128 128),Z2273,Z2273⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z544 u79 79),(R Z5303 u87 87),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1473 u31 31),Z6030,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2582,Z7302,Z2582,Z2582⟩,Z3493⟩,⟨⟨(R u78 Z797 78),(R (R Z5421 u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1805,Z6350,Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R (R (R Z7538 u31 31) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4302 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1122 86),(R Z5706 u124 124),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2079 u103 103),(R (R Z6877 u64 64) u128 128),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2937 121),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z5204 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1362 u31 31),Z5797,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2334,(R (R Z7094 u64 64) u128 128),Z2334,Z2334⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u68 Z581 68),Z5328,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1532 78),(R (R Z6100 u64 64) u128 128),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2635,(R (R Z7391 u64 64) u128 128),Z2635,Z2635⟩,Z3589⟩,⟨⟨(R u86 Z895 86),Z5477,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1838 4),Z6474,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4475 u42 42) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,(R Z5730 u103 103),Z1182,Z1182⟩,⟨Z2193,(R (R Z6931 u64 64) u128 128),Z2193,Z2193⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z379 68),(R (R (R (R Z5258 u42 42) u87 87) u103 103) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1384,Z5833,Z1384,Z1384⟩,⟨Z2433,(R (R Z7187 u64 64) u128 128),Z2433,Z2433⟩,Z3339⟩,⟨⟨(R u78 Z635 78),(R Z5364 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1618 32),Z6182,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2674,Z7442,Z2674,Z2674⟩,Z3635⟩,⟨⟨(R Z968 u87 87),(R (R Z5539 u103 103) u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1903 117),(R Z6577 u31 31),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R (R Z7722 u64 64) u128 128),Z2806,Z2806⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R Z5584 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,(R Z6702 u47 47),Z1973,Z1973⟩,⟨Z2891,(R (R (R Z7786 u31 31) u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4572 u42 42) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,(R (R Z7000 u64 64) u128 128),Z2238,Z2238⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z472 78),(R Z5283 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1423,Z5974,Z1423,Z1423⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R (R Z7264 u31 31) u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3420⟩,⟨⟨(R u15 Z707 15),Z5388,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1736 u42 42),Z6302,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2718 u124 124),(R Z7479 u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4238 u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1107 86),Z5675,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2046,Z6787,Z2046,Z2046⟩,⟨(R u57 Z2921 57),(R (R Z7832 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,Z4656,Z281,Z281⟩,⟨Z1325,(R (R Z5781 u42 42) u106 106),Z1325,Z1325⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z7033 u64 64) u110 110) u128 128),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z551 4),(R Z5309 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1495,Z6046,Z1495,Z1495⟩,⟨Z2600,(R (R Z7331 u64 64) u128 128),Z2600,Z2600⟩,Z3536⟩,⟨⟨(R u65 Z840 65),(R (R Z5461 u103 103) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u103 103),Z6378,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2741 117),Z7583,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4346,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1126 86),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2083,Z6885,Z2083,Z2083⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z351 4),(R Z5213 u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1367 u31 31),(R Z5804 u124 124),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2345 u110 110),Z7123,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3256⟩,⟨⟨(R u68 Z589 68),Z5334,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1536 78),Z6118,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2649,(R (R Z7397 u64 64) u128 128),Z2649,Z2649⟩,Z3595⟩,⟨⟨(R u86 Z903 86),Z5492,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1854 68),Z6494,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4515 u42 42) u103 103) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1200 32),(R Z5745 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2216,Z6941,Z2216,Z2216⟩,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5264 u87 87) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z5839,Z1389,Z1389⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7198 u110 110),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3353⟩,⟨⟨(R u78 Z680 78),(R Z5369 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6206,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2679,(R Z7450 u47 47),Z2679,Z2679⟩,Z3644⟩,⟨⟨(R u4 Z976 4),(R (R Z5544 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),(R (R Z6626 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2810 53),(R (R Z7732 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),(R Z5658 u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1984,Z6716,Z1984,Z1984⟩,⟨Z2904,(R (R (R Z7796 u31 31) u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1282,(R (R Z5769 u42 42) u106 106),Z1282,Z1282⟩,⟨Z2242,(R Z7004 u31 31),Z2242,Z2242⟩,(R Z3078 u64 64)⟩,⟨⟨(R u15 Z505 15),(R Z5290 u87 87),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1444 u124 124),Z5990,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7286 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3430⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z5395,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1761,Z6322,Z1761,Z1761⟩,⟨(R u53 Z2724 53),(R (R (R Z7485 u64 64) u110 110) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4270 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1114 86),(R Z5690 u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2067,Z6823,Z2067,Z2067⟩,⟨(R u57 Z2928 57),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4722 u124 124),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1335,(R (R Z5785 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2295,Z7037,Z2295,Z2295⟩,Z3183⟩,⟨⟨(R u4 Z560 4),Z5313,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,Z6078,Z1499,Z1499⟩,⟨Z2607,(R (R Z7361 u64 64) u128 128),Z2607,Z2607⟩,Z3543⟩,⟨⟨Z859,(R (R Z5467 u42 42) u106 106),Z859,Z859⟩,⟨(R u4 Z1825 4),Z6418,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4398,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1132,(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),Z1132,Z1132⟩,⟨(R u57 Z2102 57),Z6909,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5225 u42 42) u87 87) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1372,Z5812,Z1372,Z1372⟩,⟨Z2351,(R (R (R Z7144 u31 31) u64 64) u128 128),Z2351,Z2351⟩,(R Z3260 u128 128)⟩,⟨⟨Z599,Z5355,Z599,Z599⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6142,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2661,Z7418,Z2661,Z2661⟩,Z3613⟩,⟨⟨Z935,(R Z5506 u124 124),Z935,Z935⟩,⟨(R u68 Z1862 68),Z6526,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2782 117),(R Z7688 u31 31),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4554 u42 42) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5752 u103 103),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2222,Z6953,Z2222,Z2222⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5269 u42 42) u87 87) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z5855,Z1393,Z1393⟩,⟨Z2465,(R (R Z7226 u64 64) u128 128),Z2465,Z2465⟩,Z3372⟩,⟨⟨(R u78 Z686 78),(R (R Z5374 u42 42) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1663 1),(R Z6222 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2684,(R (R (R Z7460 u31 31) u64 64) u128 128),Z2684,Z2684⟩,Z3672⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,Z6646,Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4190 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5664 u42 42) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2003 u47 47),(R (R Z6730 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2909 u128 128),(R (R Z7811 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z4582 u42 42) u106 106),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1302,(R (R Z5773 u42 42) u106 106),Z1302,Z1302⟩,⟨(R Z2264 u42 42),(R Z7013 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z529,(R Z5298 u87 87),Z529,Z529⟩,⟨(R Z1469 u31 31),(R Z6014 u110 110),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3467⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5403,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1771,(R Z6338 u47 47),Z1771,Z1771⟩,⟨(R u53 Z2729 53),Z7495,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4282,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1118 86),Z5694,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2073,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2073,Z2073⟩,⟨(R u121 Z2932 121),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,(R (R (R Z5198 u42 42) u87 87) u106 106),Z334,Z334⟩,⟨Z1339,Z5790,Z1339,Z1339⟩,⟨(R Z2319 u47 47),Z7053,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u4 Z566 4),Z5318,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1507,Z6094,Z1507,Z1507⟩,⟨Z2611,(R (R (R Z7369 u31 31) u64 64) u128 128),Z2611,Z2611⟩,Z3574⟩,⟨⟨(R Z887 u22 22),(R (R Z5471 u42 42) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1833 4),Z6442,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R Z7640 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4416,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1151 u31 31),(R Z5721 u103 103),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 Z2126 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z372 68),(R Z5251 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1377,Z5824,Z1377,Z1377⟩,⟨(R (R Z2373 u14 14) u42 42),(R (R Z7172 u64 64) u128 128),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,Z3319⟩,⟨⟨(R u78 Z631 78),Z5359,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z6166 u64 64) u128 128),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2667,(R Z7431 u47 47),Z2667,Z2667⟩,Z3617⟩,⟨⟨Z958,Z5530,Z958,Z958⟩,⟨(R u53 Z1874 53),(R Z6554 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R (R Z7704 u31 31) u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4559 u42 42) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1248 57),(R (R Z5757 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,Z6976,Z2228,Z2228⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5274 u42 42) u87 87) u106 106) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1401 32),(R Z5866 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7247 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3378⟩,⟨⟨(R u78 Z695 78),(R (R Z5378 u42 42) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1694 65),Z6234,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2699,(R Z7465 u47 47),Z2699,Z2699⟩,Z3684⟩,⟨⟨(R u4 Z990 4),Z5557,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1945,(R Z6662 u47 47),Z1945,Z1945⟩,⟨(R u117 Z2834 117),(R Z7760 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),Z5575,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,Z6682,Z1966,Z1966⟩,⟨(R Z2881 u64 64),(R (R Z7768 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4567 u42 42) u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1270 121),(R (R Z5762 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,(R Z6992 u31 31),Z2235,Z2235⟩,(R u121 Z3040 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5280 u87 87),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1412 32),Z5962,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2489,(R Z7260 u31 31),Z2489,Z2489⟩,Z3415⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5385,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1712,(R (R Z6290 u64 64) u128 128),Z1712,Z1712⟩,⟨Z2715,(R (R Z7473 u64 64) u128 128),Z2715,Z2715⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4216 u42 42) u87 87) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1103 86),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2040,(R Z6761 u47 47),Z2040,Z2040⟩,⟨(R u57 Z2917 57),(R (R Z7826 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4613,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1316,(R (R Z5778 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2275,(R Z7028 u47 47),Z2275,Z2275⟩,Z3158⟩,⟨⟨(R Z545 u79 79),(R (R Z5304 u87 87) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1476,Z6034,Z1476,Z1476⟩,⟨Z2585,(R Z7303 u110 110),Z2585,Z2585⟩,Z3495⟩,⟨⟨(R u78 Z799 78),Z5429,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1813 u103 103),Z6358,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2738 117),Z7540,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4306,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1123 86),Z5707,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2080 u103 103),(R (R (R Z6880 u64 64) u110 110) u128 128),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2938 121),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z5206 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1363 u31 31),Z5798,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2336,Z7112,Z2336,Z2336⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u68 Z583 68),(R Z5329 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1533,Z6102,Z1533,Z1533⟩,⟨Z2639,(R (R Z7392 u47 47) u110 110),Z2639,Z2639⟩,Z3591⟩,⟨⟨(R u86 Z897 86),(R Z5478 u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1848 68),(R Z6478 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4496,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1187 32),(R Z5734 u103 103),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2198,(R Z6937 u31 31),Z2198,Z2198⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z387,(R (R Z5259 u87 87) u103 103),Z387,Z387⟩,⟨Z1386,(R Z5835 u124 124),Z1386,Z1386⟩,⟨Z2439,(R Z7193 u31 31),Z2439,Z2439⟩,Z3341⟩,⟨⟨Z644,(R Z5365 u103 103),Z644,Z644⟩,⟨(R u32 Z1620 32),Z6186,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2675,(R (R Z7443 u64 64) u128 128),Z2675,Z2675⟩,Z3637⟩,⟨⟨(R Z969 u87 87),(R Z5540 u103 103),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1905 117),(R (R Z6590 u31 31) u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2807 53),(R (R Z7726 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R Z5585 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1974 u110 110),(R (R (R Z6705 u47 47) u64 64) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2895,(R (R (R Z7790 u31 31) u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4573 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1277 121),(R (R Z5766 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,(R Z7001 u31 31),Z2239,Z2239⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z478 78),(R Z5285 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1441 u96 96),Z5978,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7269 u47 47),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3422⟩,⟨⟨(R u15 Z710 15),Z5390,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1738 u42 42),Z6306,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2721 53),(R Z7480 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4246 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1108 86),Z5683,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2052,(R Z6790 u47 47),Z2052,Z2052⟩,⟨(R u57 Z2922 57),(R Z7834 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z289 15),Z4666,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1328,(R (R Z5782 u42 42) u106 106),Z1328,Z1328⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7034 u47 47),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z5310 u87 87) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1496,Z6054,Z1496,Z1496⟩,⟨Z2601,(R (R Z7342 u64 64) u128 128),Z2601,Z2601⟩,Z3538⟩,⟨⟨(R u65 Z845 65),(R (R Z5464 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u103 103),Z6382,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2742 117),(R Z7584 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4362,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1127 86),(R (R (R Z5711 u42 42) u103 103) u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 Z2095 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z352 4),(R Z5214 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1368,Z5807,Z1368,Z1368⟩,⟨(R Z2346 u110 110),(R (R Z7127 u64 64) u128 128),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3257⟩,⟨⟨(R u68 Z590 68),Z5338,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6122,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2658,Z7398,Z2658,Z2658⟩,Z3596⟩,⟨⟨(R u86 Z908 86),(R Z5496 u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1857 68),Z6502,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2761 53),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1202 32),(R Z5748 u103 103),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2219,(R Z6942 u110 110),Z2219,Z2219⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z5843,Z1390,Z1390⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7199 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3355⟩,⟨⟨(R u78 Z681 78),(R (R Z5370 u103 103) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6210,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2680,(R (R Z7452 u64 64) u128 128),Z2680,Z2680⟩,Z3647⟩,⟨⟨(R u4 Z978 4),(R (R Z5545 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1919 u103 103),Z6630,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2817 53),(R (R Z7738 u31 31) u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z5660 u103 103) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1998 u47 47),Z6719,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2906 u128 128),Z7801,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,(R (R Z5770 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2248,(R (R Z7005 u31 31) u110 110),Z2248,Z2248⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z512 15),(R Z5294 u87 87),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6002,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7287 u47 47) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3460⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z5396,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R Z1762 u106 106),Z6326,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2725 53),(R Z7486 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4274 u42 42) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1115 86),Z5691,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2068,(R (R Z6828 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u57 Z2929 57),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5193 u87 87),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1336,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1336,Z1336⟩,⟨Z2302,Z7038,Z2302,Z2302⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u4 Z561 4),Z5315,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,Z6082,Z1500,Z1500⟩,⟨Z2608,(R Z7365 u31 31),Z2608,Z2608⟩,Z3563⟩,⟨⟨Z864,(R (R Z5468 u42 42) u106 106),Z864,Z864⟩,⟨(R u4 Z1827 4),Z6422,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R (R (R Z7629 u64 64) u110 110) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4406,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1135,(R (R (R Z5715 u42 42) u103 103) u106 106),Z1135,Z1135⟩,⟨(R u121 Z2121 121),Z6910,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z5247 u87 87) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1373,(R Z5814 u124 124),Z1373,Z1373⟩,⟨Z2356,Z7146,Z2356,Z2356⟩,(R Z3261 u128 128)⟩,⟨⟨(R u15 Z611 15),Z5356,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1592,Z6146,Z1592,Z1592⟩,⟨Z2663,Z7421,Z2663,Z2663⟩,Z3614⟩,⟨⟨Z940,(R Z5521 u103 103),Z940,Z940⟩,⟨(R u68 Z1863 68),(R (R Z6530 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7693 u110 110),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4556 u42 42) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,(R (R Z5753 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2224,(R (R Z6958 u64 64) u128 128),Z2224,Z2224⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5270 u42 42) u87 87) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,Z5858,Z1394,Z1394⟩,⟨Z2467,(R Z7235 u47 47),Z2467,Z2467⟩,Z3373⟩,⟨⟨(R u78 Z689 78),(R (R Z5375 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1666 1),Z6226,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2692,Z7461,Z2692,Z2692⟩,Z3675⟩,⟨⟨(R u4 Z986 4),(R (R Z5549 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1938,(R (R Z6650 u64 64) u128 128),Z1938,Z1938⟩,⟨(R u53 Z2821 53),(R Z7755 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4198 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5665 u42 42) u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2030,Z6734,Z2030,Z2030⟩,⟨(R Z2910 u128 128),(R (R (R Z7814 u64 64) u110 110) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4583 u42 42) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1305,(R (R Z5774 u42 42) u106 106),Z1305,Z1305⟩,⟨(R Z2266 u42 42),(R (R Z7015 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z535,(R Z5299 u87 87),Z535,Z535⟩,⟨(R Z1470 u31 31),(R Z6018 u47 47),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2560,(R (R Z7292 u64 64) u128 128),Z2560,Z2560⟩,Z3488⟩,⟨⟨(R u15 Z765 15),Z5404,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1782,Z6342,Z1782,Z1782⟩,⟨(R u53 Z2732 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4290,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1119 86),(R Z5695 u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2076,(R (R Z6862 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u121 Z2933 121),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z5199 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1340,Z5791,Z1340,Z1340⟩,⟨Z2320,Z7071,Z2320,Z2320⟩,Z3211⟩,⟨⟨(R u68 Z574 68),Z5319,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1513 32),(R (R Z6097 u64 64) u128 128),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2613,(R Z7380 u47 47),Z2613,Z2613⟩,Z3575⟩,⟨⟨Z888,Z5473,Z888,Z888⟩,⟨(R u4 Z1834 4),(R (R Z6446 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4472 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1153 u31 31),(R Z5723 u103 103),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 Z2128 121),(R Z6923 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z373 68),(R Z5253 u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1378,Z5826,Z1378,Z1378⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7179 u31 31),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,Z3323⟩,⟨⟨(R u78 Z632 78),Z5361,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6170,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2668,(R (R Z7433 u64 64) u128 128),Z2668,Z2668⟩,Z3619⟩,⟨⟨(R Z964 u87 87),(R (R (R Z5532 u42 42) u103 103) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u53 Z1879 53),(R (R Z6565 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),Z7706,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3827⟩⟩,⟨⟨⟨Z175,(R (R Z4560 u42 42) u106 106),Z175,Z175⟩,⟨(R u57 Z1253 57),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2230,(R Z6979 u47 47),Z2230,Z2230⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5275 u42 42) u87 87) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1403,(R Z5869 u124 124),Z1403,Z1403⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7248 u31 31),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3380⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5379 u42 42) u106 106) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1698 65),Z6246,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2704,Z7466,Z2704,Z2704⟩,Z3686⟩,⟨⟨(R u68 Z999 68),Z5562,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1948,Z6666,Z1948,Z1948⟩,⟨(R u117 Z2843 117),(R (R Z7762 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),Z5582,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1971 u110 110),(R (R Z6686 u64 64) u128 128),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2883 u64 64),(R (R (R Z7775 u31 31) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4568 u42 42) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),(R (R Z5763 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,(R Z6997 u110 110),Z2236,Z2236⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z464 u42 42),(R Z5281 u87 87),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1413 32),Z5966,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2498,(R (R Z7261 u31 31) u110 110),Z2498,Z2498⟩,Z3417⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5386,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1718,Z6294,Z1718,Z1718⟩,⟨(R Z2716 u124 124),(R Z7476 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4230 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1104 86),(R (R Z5670 u42 42) u106 106),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2042,(R (R Z6763 u64 64) u128 128),Z2042,Z2042⟩,⟨(R u57 Z2918 57),(R (R (R Z7829 u64 64) u110 110) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4614,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1317,(R (R Z5779 u42 42) u106 106),Z1317,Z1317⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7030 u64 64) u128 128),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3175⟩,⟨⟨Z546,(R Z5305 u87 87),Z546,Z546⟩,⟨Z1485,Z6038,Z1485,Z1485⟩,⟨Z2598,(R Z7304 u47 47),Z2598,Z2598⟩,Z3498⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5444 u42 42) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1814 u103 103),Z6362,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2739 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4308,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1124 86),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2081 u103 103),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z5211 u87 87) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1364 u31 31),Z5800,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2342 u110 110),(R (R Z7117 u64 64) u128 128),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u68 Z586 68),(R (R Z5330 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6110,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2645,(R (R (R Z7394 u64 64) u110 110) u128 128),Z2645,Z2645⟩,Z3593⟩,⟨⟨Z899,Z5479,Z899,Z899⟩,⟨(R u68 Z1851 68),(R (R Z6490 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4513 u42 42) u103 103) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1190 32),(R (R Z5735 u103 103) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2212 u47 47),Z6938,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z2999⟩,⟨⟨(R u1 Z389 1),(R (R Z5260 u87 87) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,Z5837,Z1387,Z1387⟩,⟨(R (R Z2449 u79 79) u103 103),Z7194,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3351⟩,⟨⟨(R Z651 u79 79),(R Z5366 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1623 32),Z6190,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2677,(R Z7444 u31 31),Z2677,Z2677⟩,Z3641⟩,⟨⟨Z970,(R (R Z5542 u42 42) u106 106),Z970,Z970⟩,⟨(R u117 Z1907 117),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),Z5586,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1975 u110 110),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2897,(R (R (R (R Z7793 u31 31) u64 64) u110 110) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4574 u42 42) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),(R (R Z5767 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,(R Z7002 u31 31),Z2240,Z2240⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z490 u106 106),(R Z5288 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5982,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7282 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3424⟩,⟨⟨(R u15 Z716 15),Z5393,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1744,Z6310,Z1744,Z1744⟩,⟨(R u53 Z2722 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3724⟩⟩,⟨⟨⟨Z35,Z4254,Z35,Z35⟩,⟨(R u86 Z1110 86),Z5685,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2053,(R (R Z6792 u64 64) u128 128),Z2053,Z2053⟩,⟨(R u57 Z2926 57),(R (R Z7836 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4704,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1329,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1329,Z1329⟩,⟨(R Z2293 u124 124),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z5311 u87 87) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1497,Z6062,Z1497,Z1497⟩,⟨Z2602,(R Z7344 u31 31),Z2602,Z2602⟩,Z3540⟩,⟨⟨(R u65 Z849 65),(R (R Z5465 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z6394,Z1818,Z1818⟩,⟨(R u117 Z2743 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4382 u42 42) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1128 86),(R (R (R Z5712 u42 42) u103 103) u106 106),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 Z2099 57),Z6904,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z5219 u87 87) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1369,(R Z5808 u124 124),Z1369,Z1369⟩,⟨Z2347,Z7132,Z2347,Z2347⟩,(R Z3258 u128 128)⟩,⟨⟨(R u68 Z592 68),(R Z5352 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u86 Z1544 86),Z6126,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2659,Z7409,Z2659,Z2659⟩,Z3601⟩,⟨⟨Z914,(R Z5500 u124 124),Z914,Z914⟩,⟨(R u68 Z1859 68),Z6510,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4524 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1221 86),(R (R Z5750 u103 103) u124 124),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2220,(R Z6943 u47 47),Z2220,Z2220⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5266 u87 87) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5848,Z1391,Z1391⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z7201 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3357⟩,⟨⟨(R u78 Z683 78),(R Z5371 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6214,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2681,(R Z7456 u31 31),Z2681,Z2681⟩,Z3649⟩,⟨⟨(R u4 Z980 4),(R (R Z5546 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z6634,Z1924,Z1924⟩,⟨(R u53 Z2818 53),(R (R (R Z7740 u31 31) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1039 53),(R Z5661 u103 103),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2001 u47 47),Z6725,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2907 u128 128),(R (R Z7802 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z225,(R (R (R Z4580 u42 42) u106 106) u124 124),Z225,Z225⟩,⟨Z1299,(R (R (R Z5771 u42 42) u106 106) u124 124),Z1299,Z1299⟩,⟨Z2250,(R (R Z7006 u31 31) u47 47),Z2250,Z2250⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z517,(R (R Z5295 u87 87) u124 124),Z517,Z517⟩,⟨(R (R Z1446 u96 96) u124 124),Z6006,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3462⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z5398,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R Z1763 u106 106),Z6330,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2726 53),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4275 u42 42) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1116 86),Z5692,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2070,(R (R Z6838 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u121 Z2930 121),(R (R Z7842 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z5196 u87 87),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1337,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1337,Z1337⟩,⟨(R Z2316 u47 47),Z7048,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z563 4),(R Z5316 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1501 32),(R Z6086 u110 110),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2609,(R (R Z7366 u31 31) u110 110),Z2609,Z2609⟩,Z3566⟩,⟨⟨Z879,(R (R Z5469 u42 42) u106 106),Z879,Z879⟩,⟨(R u4 Z1828 4),Z6426,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4410 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1136,(R (R (R Z5716 u42 42) u103 103) u106 106),Z1136,Z1136⟩,⟨(R u121 Z2123 121),(R Z6913 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5248 u42 42) u87 87) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1374,(R Z5820 u124 124),Z1374,Z1374⟩,⟨Z2362,(R (R Z7162 u64 64) u128 128),Z2362,Z2362⟩,Z3263⟩,⟨⟨(R u15 Z613 15),Z5357,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6150,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2665,(R (R Z7422 u64 64) u128 128),Z2665,Z2665⟩,Z3615⟩,⟨⟨Z941,(R (R Z5522 u42 42) u106 106),Z941,Z941⟩,⟨(R u68 Z1864 68),Z6542,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2784 117),(R Z7694 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4557 u42 42) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1239 57),(R (R Z5755 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,Z6964,Z2225,Z2225⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5271 u42 42) u87 87) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1395 32),(R Z5860 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2469,(R (R Z7237 u64 64) u128 128),Z2469,Z2469⟩,Z3375⟩,⟨⟨(R u78 Z690 78),(R (R Z5376 u42 42) u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1689 65),(R (R Z6230 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,Z7462,Z2693,Z2693⟩,Z3680⟩,⟨⟨(R u4 Z987 4),(R (R Z5550 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1939,Z6654,Z1939,Z1939⟩,⟨(R u53 Z2822 53),(R Z7756 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4205 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5666 u42 42) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2032,Z6740,Z2032,Z2032⟩,⟨(R Z2911 u128 128),(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R (R Z4584 u42 42) u106 106),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1310,(R (R Z5775 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2267,(R Z7019 u47 47),Z2267,Z2267⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z540 u79 79),(R (R Z5300 u87 87) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1471 u31 31),Z6022,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2576,(R Z7298 u31 31),Z2576,Z2576⟩,Z3489⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5406,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1787,(R (R Z6346 u64 64) u128 128),Z1787,Z1787⟩,⟨(R u53 Z2735 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4296,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1120 86),Z5698,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2077 u103 103),(R (R Z6868 u64 64) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2934 121),(R (R Z7848 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z5200 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1341,Z5792,Z1341,Z1341⟩,⟨(R Z2321 u47 47),Z7077,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z577 68),Z5320,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R Z6098 u64 64) u128 128),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2623,(R (R Z7387 u64 64) u128 128),Z2623,Z2623⟩,Z3577⟩,⟨⟨Z892,Z5474,Z892,Z892⟩,⟨(R u4 Z1836 4),Z6466,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R Z7649 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4473 u42 42) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1154 u31 31),(R Z5728 u103 103),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2131 u106 106),Z6924,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z377 68),(R Z5254 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1379,Z5828,Z1379,Z1379⟩,⟨Z2428,Z7180,Z2428,Z2428⟩,Z3331⟩,⟨⟨(R u78 Z633 78),Z5362,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6174,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2671,Z7439,Z2671,Z2671⟩,Z3620⟩,⟨⟨(R Z966 u87 87),(R Z5535 u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1885 53),(R (R Z6566 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7711 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4562 u42 42) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1254 57),(R (R Z5759 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2232,(R (R Z6981 u64 64) u128 128),Z2232,Z2232⟩,(R u121 Z3037 121)⟩,⟨⟨Z436,(R (R (R Z5276 u42 42) u87 87) u106 106),Z436,Z436⟩,⟨Z1404,(R Z5872 u124 124),Z1404,Z1404⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7253 u110 110),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3382⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5380 u42 42) u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1700 65),Z6254,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2705,Z7468,Z2705,Z2705⟩,Z3688⟩,⟨⟨(R u68 Z1002 68),(R Z5563 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,(R (R Z6670 u64 64) u128 128),Z1954,Z1954⟩,⟨Z2859,(R (R (R Z7765 u64 64) u110 110) u128 128),Z2859,Z2859⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28766 ok28766)
