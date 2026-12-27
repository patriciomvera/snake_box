import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s25737 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981879282806980652) (lf 90117) (lf 90117)) (node (lf 31339772698647) (lf 9298239994716249522262) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202699612375) (lf 990874387568099350) (lf 140202699612375) (lf 140202699612375)) (lf 2089087)) (node (node (lf 1140973581) (lf 119852807667764) (lf 1140973581) (lf 1140973581)) (node (lf 8338874188302428700867) (lf 855762001170251790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 114360215797796) (lf 132506789404901) (lf 132506789404901)) (lf 3309881)) (node (node (lf 4228079631) (lf 1144016568389681206) (lf 4228079631) (lf 4228079631)) (node (lf 43435743043599) (lf 1859644) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 118760544075846) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 8560118009301034123428) (lf 1026922976333529146) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9076770979996205891734) (lf 7674539167076483022862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8389566565) (lf 102263641718842))) (node (node (node (lf 122887) (lf 837764093925867564) (lf 122887) (lf 122887)) (node (lf 94905178124558541550665770) (lf 9298239996915272777818) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738600517712) (lf 120956346138646) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3482023)) (node (node (lf 14027071633) (lf 1144016568389681204) (lf 14027071633) (lf 14027071633)) (node (lf 1646665) (lf 16845553686) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 122056931524646) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457357)) (node (node (lf 2617548835) (lf 1026940568519524406) (lf 2617548835) (lf 2617548835)) (node (lf 7583965257) (lf 15235416144) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 127558247841886) (lf 62129454063665) (lf 62129454063665)) (lf 3219847)) (node (node (lf 33538124849165) (lf 9372026955618059157562) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133398278171) (lf 96766553096206) (lf 51133398278171) (lf 51133398278171)) (lf 8523800631) (lf 136348502523982))) (node (node (node (lf 1646727) (lf 1116987273641574444) (lf 1646727) (lf 1646727)) (node (lf 1423205656064114740) (lf 1144046255204073568) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 130307766132901) (lf 8191210137324945391642) (lf 130307766132901) (lf 130307766132901)) (lf 3490079)) (node (node (lf 5973155865) (lf 1117012562409111604) (lf 5973155865) (lf 5973155865)) (node (lf 14564270277) (lf 15235022880) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 108863999754296) (lf 1958125) (lf 1958125)) (lf 3391835)) (node (node (lf 125355869642914) (lf 1117019159478976566) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698602707) (lf 82472767504396) (lf 14698602707) (lf 14698602707)) (lf 1085498367650955440) (lf 94564442800133)) (node (node (lf 4228259855) (lf 125351037239374) (lf 4228259855) (lf 4228259855)) (node (lf 9224362949183415074970) (lf 118756785979406) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 13872496543863466033208) (lf 125353386082400))) (node (node (node (lf 13624369291) (lf 1135001672419639340) (lf 13624369291) (lf 13624369291)) (node (lf 12819308721) (lf 9372063014101892137072) (lf 12819308721) (lf 12819308721)) (node (lf 8781695141208057757862) (lf 999887084515196960) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522863)) (node (node (lf 14832377997) (lf 1135033558256894004) (lf 14832377997) (lf 14832377997)) (node (lf 5436432397) (lf 16845684774) (lf 5436432397) (lf 5436432397)) (node (lf 8389533805) (lf 14898937916) (lf 8389533805) (lf 8389533805)) (lf 3359079)) (node (node (lf 7046766631) (lf 1144016568389845050) (lf 7046766631) (lf 7046766631)) (node (lf 52232641372183) (lf 114358605185036) (lf 52232641372183) (lf 52232641372183)) (lf 2007251) (lf 138546787024901)) (node (node (lf 16174686381) (lf 1144052852273938510) (lf 16174686381) (lf 16174686381)) (node (lf 53332690001999) (lf 8117288050842128351254) (lf 53332690001999) (lf 53332690001999)) (lf 1007675) (lf 1117024657037197319)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987273641361452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730988573316399126) (lf 1026940568519573594) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17047478490) (lf 8191210135125922136086) (lf 17047478490) (lf 17047478490)) (lf 14093884496544365527102)) (node (node (lf 2214731789) (lf 136347495350324) (lf 2214731789) (lf 2214731789)) (node (lf 15369543875) (lf 15234875406) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404873) (lf 101166210285606) (lf 132506789404873) (lf 132506789404873)) (lf 3473723)) (node (node (lf 6375530511) (lf 131948912164918) (lf 6375530511) (lf 6375530511)) (node (lf 100949364644900102929465358) (lf 1022431477910601798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 925807) (lf 127556637229126) (lf 925807) (lf 925807)) (lf 3359091)) (node (node (lf 483371) (lf 1135009369001033786) (lf 483371) (lf 483371)) (node (lf 66526963769431) (lf 6125039686479826386958) (lf 66526963769431) (lf 66526963769431)) (lf 16712114405) (lf 1026922978682372154))) (node (node (node (lf 1171591) (lf 8412553061706957799468) (lf 1171591) (lf 1171591)) (node (lf 94905178124557991190806554) (lf 9372081016405773746266) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 7010483408616565243930) (lf 827491) (lf 827491)) (lf 3178761)) (node (node (lf 1237015) (lf 136347495546932) (lf 1237015) (lf 1237015)) (node (lf 7047028807) (lf 1022407286104293408) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052578913616040) (lf 999895880608219184) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440975)) (node (node (lf 12013854883) (lf 1144034160575987766) (lf 12013854883) (lf 12013854883)) (node (lf 16107839688) (lf 1022439175700070488) (lf 16107839688) (lf 16107839688)) (lf 13577312605488510795824) (lf 3441021)) (node (node (lf 97318390292645) (lf 981902372551442510) (lf 97318390292645) (lf 97318390292645)) (node (lf 104576584825608357357961242) (lf 999877188910546958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17114800375) (lf 1035945571099918422))) (node (node (node (lf 109962438246534) (lf 8412679162496524402732) (lf 109962438246534) (lf 109962438246534)) (node (lf 4228341815) (lf 8855473108646722584676) (lf 4228341815) (lf 4228341815)) (node (lf 9003056068993060733092) (lf 118757591285786) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277089)) (node (node (lf 14698111115) (lf 126450683084852) (lf 14698111115) (lf 14698111115)) (node (lf 15638143177) (lf 137999715631140) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 122058139484216) (lf 1941675) (lf 1941675)) (lf 3539291)) (node (node (lf 6912532515) (lf 1144046255204073526) (lf 6912532515) (lf 6912532515)) (node (lf 1777875) (lf 7674584201973245181964) (lf 1777875) (lf 1777875)) (lf 958547) (lf 1135001673158066220)) (node (node (lf 11142328850567661928462) (lf 138546787385422) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 68725987057755) (lf 127552879132686) (lf 68725987057755) (lf 68725987057755)) (lf 136905641238745) (lf 136347495694343))) (node (node (node (lf 11610988683) (lf 9150611975841031946284) (lf 11610988683) (lf 11610988683)) (node (lf 104465954111648) (lf 1022405085738827788) (lf 104465954111648) (lf 104465954111648)) (node (lf 62129454243941) (lf 107762877497376) (lf 62129454243941) (lf 62129454243941)) (lf 3309873)) (node (node (lf 2214813711) (lf 1135043453861691444) (lf 2214813711) (lf 2214813711)) (node (lf 6241787973) (lf 1044959919931719728) (lf 6241787973) (lf 6241787973)) (node (lf 893029) (lf 118760007204926) (lf 893029) (lf 893029)) (lf 3506535)) (node (node (lf 7046832169) (lf 8486466146488078221370) (lf 7046832169) (lf 7046832169)) (node (lf 103367511432038389123694614) (lf 5682272792713718054926) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2023635) (lf 9060335670)) (node (node (lf 1080961228892078224) (lf 9298140915524447191126) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6510338127) (lf 90170020102166) (lf 6510338127) (lf 6510338127)) (lf 2056379) (lf 1135043453861691397)))) (node (node (node (node (lf 1335435) (lf 94563234922540) (lf 1335435) (lf 1335435)) (node (lf 66524279136281) (lf 1144034160576036954) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690051105) (lf 108861718052886) (lf 53332690051105) (lf 53332690051105)) (lf 1148555360443678942)) (node (node (lf 5436088337) (lf 963872580610506804) (lf 5436088337) (lf 5436088337)) (node (lf 56630687948871) (lf 1022408384944848918) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 7674701309857208188966) (lf 136905372803301) (lf 136905372803301)) (lf 3277117)) (node (node (lf 10551960982613844508686) (lf 981902372551442486) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 6510223439) (lf 1044959921408114758) (lf 6510223439) (lf 6510223439)) (node (lf 8523735119) (lf 8560280156475442823248) (lf 8523735119) (lf 8523735119)) (lf 3539315)) (node (node (lf 12550758563) (lf 9298185936127558189114) (lf 12550758563) (lf 12550758563)) (node (lf 12691900403601495359512) (lf 7674566188674247294990) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2007269) (lf 1144016568389681157))) (node (node (node (lf 598023) (lf 9297996777246626889772) (lf 598023) (lf 598023)) (node (lf 1126004372998013082) (lf 1135032458745249888) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1859779) (lf 87971265249306) (lf 1859779) (lf 1859779)) (lf 3293449)) (node (node (lf 84023517546404981246148614) (lf 117654187327540) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5973352521) (lf 1022418281220735008) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 114361021104176) (lf 892971) (lf 892971)) (lf 3244369)) (node (node (lf 55528894341157) (lf 138546787385398) (lf 55528894341157) (lf 55528894341157)) (node (lf 131955422724240) (lf 1044959922884509788) (lf 131955422724240) (lf 131955422724240)) (lf 132507057856721) (lf 3359103)) (node (node (lf 1062946280693907620) (lf 1117010363385823310) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610379350227) (lf 104463134605326) (lf 122610379350227) (lf 122610379350227)) (lf 17114783959) (lf 1144031961552699397))) (node (node (node (lf 5033271307) (lf 8412697176895033917484) (lf 5033271307) (lf 5033271307)) (node (lf 8523341883) (lf 9298276031209849946212) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798918) (lf 127553684439066) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863)) (node (node (lf 1319067) (lf 139646433230900) (lf 1319067) (lf 1319067)) (node (lf 5302214723) (lf 1022418281623388198) (lf 5302214723) (lf 5302214723)) (node (lf 1958059) (lf 972886377069330492) (lf 1958059) (lf 1958059)) (lf 3473761)) (node (node (lf 1035920284480454790) (lf 963872580610670650) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1777861) (lf 96766418878476) (lf 1777861) (lf 1777861)) (lf 974899) (lf 119852807651335)) (node (node (lf 3288702993) (lf 1080990361923141710) (lf 3288702993) (lf 3288702993)) (node (lf 1810651) (lf 7674539171474529533974) (lf 1810651) (lf 1810651)) (lf 1121531563521802424) (lf 139647037456480))) (node (node (node (lf 139279) (lf 9298194935630231552044) (lf 139279) (lf 139279)) (node (lf 104465954111648) (lf 1022431474018287628) (lf 104465954111648) (lf 104465954111648)) (node (lf 62129454243881) (lf 8191345248612301635616) (lf 62129454243881) (lf 62129454243881)) (lf 3359031)) (node (node (lf 4228128791) (lf 963872580610506806) (lf 4228128791) (lf 4228128791)) (node (lf 12249124504285802479684) (lf 1044959920468590648) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 892973) (lf 108864805060676) (lf 892973) (lf 892973)) (lf 3391851)) (node (node (lf 12416524455) (lf 9371909862027747311674) (lf 12416524455) (lf 12416524455)) (node (lf 122610110881943) (lf 7010438366023221690382) (lf 122610110881943) (lf 122610110881943)) (lf 1859795) (lf 131948911968261)) (node (node (lf 3959873587) (lf 1080981565830070358) (lf 3959873587) (lf 3959873587)) (node (lf 6376087639) (lf 8560081966206000955414) (lf 6376087639) (lf 6376087639)) (lf 14020088513050675216444) (lf 1144050653854679160)))) (node (node (node (node (lf 106501) (lf 1080958476085542956) (lf 106501) (lf 106501)) (node (lf 16711622825) (lf 9150621008329054142554) (lf 16711622825) (lf 16711622825)) (node (lf 53332555800657) (lf 114359276273686) (lf 53332555800657) (lf 53332555800657)) (lf 9408965512754617893054)) (node (node (lf 11879456911) (lf 1035930175722176564) (lf 11879456911) (lf 11879456911)) (node (lf 963880284776317062) (lf 1022438071759241238) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899561) (lf 8191291208715307974694) (lf 136904835899561) (lf 136904835899561)) (lf 3162439)) (node (node (lf 6509830161) (lf 1117010363385823286) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434569) (lf 1022435876628267088) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114734831) (lf 120960775323736) (lf 17114734831) (lf 17114734831)) (lf 3424633)) (node (node (lf 33538124898341) (lf 9298194943326812946490) (lf 33538124898341) (lf 33538124898341)) (node (lf 136903762043081) (lf 90169483231246) (lf 136903762043081) (lf 136903762043081)) (lf 8121147479) (lf 9060483150))) (node (node (node (lf 598041) (lf 94564443078700) (lf 598041) (lf 598041)) (node (lf 68723570860085) (lf 1135033558256894048) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280644) (lf 101165404979226) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162391)) (node (node (lf 3825410071) (lf 1144031961552699444) (lf 3825410071) (lf 3825410071)) (node (lf 14027399367) (lf 1022431475360464928) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 122057602613296) (lf 811083) (lf 811083)) (lf 3227993)) (node (node (lf 125905692598437) (lf 1117018059967332406) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839151123) (lf 15571116136) (lf 5839151123) (lf 5839151123)) (lf 1085498367919587536) (lf 3473791)) (node (node (lf 1062946280693858444) (lf 1080983764853276750) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610245001371) (lf 8117504219226196017166) (lf 122610245001371) (lf 122610245001371)) (lf 66528305946681) (lf 119855827910746))) (node (node (node (lf 10403045515) (lf 1026915279752134700) (lf 10403045515) (lf 10403045515)) (node (lf 8523341879) (lf 9372026979807314968678) (lf 8523341879) (lf 8523341879)) (node (lf 131407277777063) (lf 828750296393383968) (lf 131407277777063) (lf 131407277777063)) (lf 3408175)) (node (node (lf 1810587) (lf 1135032458745249844) (lf 1810587) (lf 1810587)) (node (lf 14698504331) (lf 891803993939427366) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 999917870841004092) (lf 1663147) (lf 1663147)) (lf 3391845)) (node (node (lf 1384489) (lf 1035930175722340410) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 107761535320076) (lf 1761367) (lf 1761367)) (lf 111830139851395718072385586) (lf 126452897726516)) (node (node (lf 11216124826914660876304) (lf 1135039055815114830) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332690034775) (lf 6493974572352735019030) (lf 53332690034775) (lf 53332690034775)) (lf 2056315) (lf 1080990363466727526))) (node (node (node (lf 79174434898054) (lf 9372080991117006307372) (lf 79174434898054) (lf 79174434898054)) (node (lf 13356277955) (lf 16845471756) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 96768029491236) (lf 66528037642313) (lf 66528037642313)) (lf 3522871)) (node (node (lf 6375858209) (lf 1035930175722176566) (lf 6375858209) (lf 6375858209)) (node (lf 12249124504285802430476) (lf 124809065988156) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16980484325) (lf 120959433146436) (lf 16980484325) (lf 16980484325)) (lf 3539307)) (node (node (lf 15637749925) (lf 8855419042361449857082) (lf 15637749925) (lf 15637749925)) (node (lf 122609976533143) (lf 8191029986742780477454) (lf 122609976533143) (lf 122609976533143)) (lf 2007157) (lf 136347495350279)) (node (node (lf 93091568025198314593337380) (lf 8486529212276024311894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364418639) (lf 101165136543766) (lf 69825364418639) (lf 69825364418639)) (lf 139105000128748) (lf 94561624293420))))) (node (node (node (node (node (lf 155659) (lf 94564442865708) (lf 155659) (lf 155659)) (node (lf 34638307581975) (lf 9298276023513268551766) (lf 34638307581975) (lf 34638307581975)) (node (lf 139652943790294) (lf 999881586957058070) (lf 139652943790294) (lf 139652943790294)) (lf 14093884496544902529118)) (node (node (lf 2214731791) (lf 6442893364) (lf 2214731791) (lf 2214731791)) (node (lf 1613893) (lf 1022425976594284558) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 122056797306916) (lf 136904835916005) (lf 136904835916005)) (lf 3359035)) (node (node (lf 6375563279) (lf 6443089974) (lf 6375563279) (lf 6375563279)) (node (lf 52232104501263) (lf 2056252) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211047) (lf 8191345269503022563398) (lf 7584211047) (lf 7584211047)) (lf 3482023)) (node (node (lf 1400875) (lf 1035930175722487866) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061472918) (lf 8117261024846317568014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8389566517) (lf 102261024309253))) (node (node (node (lf 188423) (lf 7896044227642150830124) (lf 188423) (lf 188423)) (node (lf 94905178124558541550665754) (lf 9372026973210245202010) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600517664) (lf 122055857782806) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3514795)) (node (node (lf 14027202705) (lf 119852807864372) (lf 14027202705) (lf 14027202705)) (node (lf 4899528773) (lf 1022405086678351898) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 127554489745446) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490125)) (node (node (lf 11208532131) (lf 1080983764853276726) (lf 11208532131) (lf 11208532131)) (node (lf 7584096337) (lf 16846028880) (lf 7584096337) (lf 7584096337)) (lf 13577312605488510992464) (lf 3375485)) (node (node (lf 90673421238059478307651620) (lf 9298276008120105762874) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232909905947) (lf 828740400788733966) (lf 52232909905947) (lf 52232909905947)) (lf 7986798679) (lf 138547525812302))) (node (node (node (lf 1384593) (lf 1135001672419491884) (lf 1384593) (lf 1384593)) (node (lf 1423205656064114732) (lf 1135043453861691488) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 128108474179749) (lf 104463939911706) (lf 128108474179749) (lf 128108474179749)) (lf 3522847)) (node (node (lf 1269787) (lf 1135026961187029044) (lf 1269787) (lf 1269787)) (node (lf 15638012101) (lf 16845635616) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 8191291218610912624696) (lf 1941731) (lf 1941731)) (lf 3440987)) (node (node (lf 125355869667493) (lf 1135033558256894006) (lf 125355869667493) (lf 125355869667493)) (node (lf 14430134467) (lf 84671790792716) (lf 14430134467) (lf 14430134467)) (lf 1085497268139327664) (lf 94567060471852)) (node (node (lf 4228177935) (lf 126450683084878) (lf 4228177935) (lf 4228177935)) (node (lf 9224371956382669815962) (lf 8191345238716696985614) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 113643491687329514818043960) (lf 126452897726560))) (node (node (node (lf 7453250302387237781643) (lf 1144008871808598060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819308705) (lf 9372081028500401651824) (lf 12819308705) (lf 12819308705)) (node (lf 9076843046387410583718) (lf 10737909792) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211569)) (node (node (lf 1810573) (lf 1117024657037197364) (lf 1810573) (lf 1810573)) (node (lf 6241738821) (lf 124806381404208) (lf 6241738821) (lf 6241738821)) (node (lf 925805) (lf 107764890763326) (lf 925805) (lf 925805)) (lf 3408231)) (node (node (lf 3288670245) (lf 8043744288718243676218) (lf 3288670245) (lf 3288670245)) (node (lf 103367511432038939215151174) (lf 8191345237617185357836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007219) (lf 138546787024903)) (node (node (lf 132503030833297) (lf 981902372954128470) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825498701911) (lf 8191075027137100775446) (lf 69825498701911) (lf 69825498701911)) (lf 2072827) (lf 1117024658043895920)))) (node (node (node (node (lf 1138823) (lf 1135001672419278892) (lf 1138823) (lf 1138823)) (node (lf 1515577) (lf 1080983764853325914) (lf 1515577) (lf 1515577)) (node (lf 17047478486) (lf 104463671476246) (lf 17047478486) (lf 17047478486)) (lf 115457101795695841518534718)) (node (node (lf 3288473613) (lf 138546787041332) (lf 3288473613) (lf 3288473613)) (node (lf 15369576645) (lf 16845488142) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404841) (lf 855775192826740774) (lf 132506789404841) (lf 132506789404841)) (lf 3506491)) (node (node (lf 6375858199) (lf 136347495546934) (lf 6375858199) (lf 6375858199)) (node (lf 100949364644900102929432590) (lf 1022435875957178438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735143) (lf 8191327260602071187536) (lf 8523735143) (lf 8523735143)) (lf 3391859)) (node (node (lf 11611234467) (lf 1144016568389992506) (lf 11611234467) (lf 11611234467)) (node (lf 53332287348761) (lf 6493974567954688507918) (lf 53332287348761) (lf 53332287348761)) (lf 2040053) (lf 1035930177937129530))) (node (node (node (lf 1237127) (lf 8486340038001930223660) (lf 1237127) (lf 1237127)) (node (lf 105015911276699) (lf 1035953265466703968) (lf 105015911276699) (lf 105015911276699)) (node (lf 843875) (lf 7674566195271317061658) (lf 843875) (lf 843875)) (lf 3211529)) (node (node (lf 5838675991) (lf 138546787237940) (lf 5838675991) (lf 5838675991)) (node (lf 5436416069) (lf 1022408385615937568) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 11811651632) (lf 909421) (lf 909421)) (lf 3457359)) (node (node (lf 12013887651) (lf 125351037239350) (lf 12013887651) (lf 12013887651)) (node (lf 14027391120) (lf 1044959922616074328) (lf 14027391120) (lf 14027391120)) (lf 132507192074449) (lf 3473789)) (node (node (lf 97318390243469) (lf 117654187327566) (lf 97318390243469) (lf 97318390243469)) (node (lf 104576584825608357357895706) (lf 9529950222) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16712130791) (lf 1117010363385823237))) (node (node (node (lf 1138699) (lf 9150548925446248644652) (lf 1138699) (lf 1138699)) (node (lf 4228341815) (lf 9298194966416557129828) (lf 4228341815) (lf 4228341815)) (node (lf 9003074083391570215076) (lf 8191345245313766752282) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195173)) (node (node (lf 14698373275) (lf 131948912312372) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 1044959919126413348) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 127555697705016) (lf 1958115) (lf 1958115)) (lf 3318163)) (node (node (lf 6912663591) (lf 1135043453861691446) (lf 6912663591) (lf 6912663591)) (node (lf 1810643) (lf 90169349013516) (lf 1810643) (lf 1810643)) (lf 958515) (lf 9060139060)) (node (node (lf 11142328850567259275278) (lf 139646433230926) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 8389369947) (lf 5903651740395191353366) (lf 8389369947) (lf 8389369947)) (lf 136904835801273) (lf 136348502524000))) (node (node (node (lf 11611021453) (lf 9298185928430976794668) (lf 11611021453) (lf 11611021453)) (node (lf 12752191664) (lf 1022407284762116108) (lf 12752191664) (lf 12752191664)) (node (lf 66527500755045) (lf 108862389141536) (lf 66527500755045) (lf 66527500755045)) (lf 3375413)) (node (node (lf 4228128795) (lf 1144050653250650164) (lf 4228128795) (lf 4228128795)) (node (lf 5436383245) (lf 15235153968) (lf 5436383245) (lf 5436383245)) (node (lf 7315693613) (lf 120959030493246) (lf 7315693613) (lf 7315693613)) (lf 3539303)) (node (node (lf 7046897705) (lf 8855401027962940342330) (lf 7046897705) (lf 7046897705)) (node (lf 122610110882003) (lf 5903633721598635327502) (lf 122610110882003) (lf 122610110882003)) (lf 2023603) (lf 119855827861558)) (node (node (lf 1466419) (lf 9371927891819419615318) (lf 1466419) (lf 1466419)) (node (lf 8523620447) (lf 6494001593950499291158) (lf 8523620447) (lf 8523620447)) (lf 2072701) (lf 1135043453861691399)))) (node (node (node (node (lf 1597579) (lf 981879282806997036) (lf 1597579) (lf 1597579)) (node (lf 11511025036863824265240) (lf 9150612001129799385178) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690018385) (lf 7969930271034297679894) (lf 53332690018385) (lf 53332690018385)) (lf 1148555360443678910)) (node (node (lf 5436219409) (lf 981886979388424244) (lf 5436219409) (lf 5436219409)) (node (lf 98531217821732469624815622) (lf 1022418280549646358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 8117423167627042734118) (lf 132506789388489) (lf 132506789388489)) (lf 3547567)) (node (node (lf 10551960982613441822734) (lf 117654187327542) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 7583965263) (lf 1044943973456347206) (lf 7583965263) (lf 7583965263)) (node (lf 1040495) (lf 120960238452816) (lf 1040495) (lf 1040495)) (lf 3252619)) (node (node (lf 12550758539) (lf 9371972912422530613306) (lf 12550758539) (lf 12550758539)) (node (lf 12691900407449987383320) (lf 8117288046444081840142) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2023543) (lf 1144016568389681159))) (node (node (node (lf 335877) (lf 9371783753541599313964) (lf 335877) (lf 335877)) (node (lf 1126002723126591642) (lf 1144039658134208608) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859747) (lf 90170288537626) (lf 1859747) (lf 1859747)) (lf 3195149)) (node (node (lf 1237126) (lf 1080981565829988404) (lf 1237126) (lf 1237126)) (node (lf 7047094345) (lf 124805307662368) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 118759067680816) (lf 909411) (lf 909411)) (lf 3408215)) (node (node (lf 88253503491431971867082756) (lf 139646433230902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 131955422724240) (lf 15235514460) (lf 131955422724240) (lf 131955422724240)) (lf 132507057856689) (lf 3383707)) (node (node (lf 8707655931444491223180) (lf 1135024762163740750) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610379350219) (lf 107761669537806) (lf 122610379350219) (lf 122610379350219)) (lf 16577781975) (lf 1144031961552699399))) (node (node (node (lf 9597722763) (lf 9150566939844758159404) (lf 9597722763) (lf 9597722763)) (node (lf 8523341883) (lf 9372081021903331885156) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 90170691190816) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457325)) (node (node (lf 10805797005) (lf 1035953265466703924) (lf 10805797005) (lf 10805797005)) (node (lf 6107553867) (lf 124805710315558) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 999907975236206652) (lf 1859787) (lf 1859787)) (lf 3490145)) (node (node (lf 1035920284480454790) (lf 981886979388588090) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 2007257) (lf 9395732492) (lf 2007257) (lf 2007257)) (lf 811091) (lf 6442876933)) (node (node (lf 7583703085) (lf 1117019159478976590) (lf 7583703085) (lf 7583703085)) (node (lf 16980353243) (lf 8117261029244364079126) (lf 16980353243) (lf 16980353243)) (lf 9187586568371679461560) (lf 1035953267681312868))) (node (node (node (lf 5301739535) (lf 9150666019036560490540) (lf 5301739535) (lf 5301739535)) (node (lf 12349472928) (lf 1022435872064864268) (lf 12349472928) (lf 12349472928)) (node (lf 66527500755017) (lf 120957017227296) (lf 66527500755017) (lf 66527500755017)) (lf 3408183)) (node (node (lf 6375612439) (lf 981886979388424246) (lf 6375612439) (lf 6375612439)) (node (lf 12249052440094292082700) (lf 15235219512) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16175177957) (lf 8191291225207982391364) (lf 16175177957) (lf 16175177957)) (lf 3441003)) (node (node (lf 15637749927) (lf 981886979791339578) (lf 15637749927) (lf 15637749927)) (node (lf 119311441649815) (lf 7305586271203111387150) (lf 119311441649815) (lf 119311441649815)) (lf 1859763) (lf 131948911968263)) (node (node (lf 12550824099) (lf 1117010363385905238) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451407) (lf 96767089967126) (lf 69825364451407) (lf 69825364451407)) (lf 14020088513050138345532) (lf 1144052852273938437)))) (node (node (node (node (lf 303109) (lf 1116987273641377836) (lf 303109) (lf 303109)) (node (lf 16644513960) (lf 9298194960918998990938) (lf 16644513960) (lf 16644513960)) (node (lf 53332555800609) (lf 118757322850326) (lf 53332555800609) (lf 53332555800609)) (lf 3162371)) (node (node (lf 14026940559) (lf 1080966172666970164) (lf 14026940559) (lf 14026940559)) (node (lf 1035937878814244998) (lf 1022439171270885398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803273) (lf 114360350015526) (lf 136905372803273) (lf 136905372803273)) (lf 3227975)) (node (node (lf 1297089471455625232) (lf 1135024762163740726) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 62128917192783) (lf 1022438075651555408) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 122060286967896) (lf 17114718439) (lf 17114718439)) (lf 3449251)) (node (node (lf 33538393350181) (lf 9371981919621785370682) (lf 33538393350181) (lf 33538393350181)) (node (lf 16711885001) (lf 7010510423617259749390) (lf 16711885001) (lf 16711885001)) (lf 8121147447) (lf 125353386082382))) (node (node (node (lf 79791760605869320014184452) (lf 1026915279751987244) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 68723570860077) (lf 1144040757645852768) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 855768595756974106) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211543)) (node (node (lf 5972893719) (lf 119853210615860) (lf 5972893719) (lf 5972893719)) (node (lf 14564270279) (lf 1022435873407041568) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 127555160834096) (lf 811051) (lf 811051)) (lf 3277145)) (node (node (lf 94569275629730) (lf 1135032458745249846) (lf 94569275629730) (lf 94569275629730)) (node (lf 1761491) (lf 16846225512) (lf 1761491) (lf 1761491)) (lf 1085498367919587504) (lf 3506559)) (node (node (lf 3288686631) (lf 1117012562409111630) (lf 3288686631) (lf 3288686631)) (node (lf 9224371956933029675210) (lf 8191291195521168441358) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 66527500640313) (lf 1135026961925505114))) (node (node (node (lf 11476787339) (lf 1035922479141093420) (lf 11476787339) (lf 11476787339)) (node (lf 1040447) (lf 9298276032309361573990) (lf 1040447) (lf 1040447)) (node (lf 128108608413863) (lf 101165807632416) (lf 128108608413863) (lf 128108608413863)) (lf 3440943)) (node (node (lf 14832328845) (lf 1144039658134208564) (lf 14832328845) (lf 14832328845)) (node (lf 119860392116362) (lf 1022435873809694758) (lf 119860392116362) (lf 119860392116362)) (node (lf 9224444023323630321834) (lf 14496235580) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424613)) (node (node (lf 2751782949) (lf 1080966172667134010) (lf 2751782949) (lf 2751782949)) (node (lf 52232775721031) (lf 108861046964236) (lf 52232775721031) (lf 52232775721031)) (lf 2023669) (lf 136347495333893)) (node (node (lf 11879686313) (lf 1144046255204073550) (lf 11879686313) (lf 11879686313)) (node (lf 53332690034767) (lf 720658407778156566) (lf 53332690034767) (lf 53332690034767)) (lf 1024123) (lf 1135033558995271782))) (node (node (node (lf 9664848006) (lf 102258474139700) (lf 9664848006) (lf 9664848006)) (node (lf 13624713411) (lf 1022399588314824718) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642281) (lf 855774093315112996) (lf 66528037642281) (lf 66528037642281)) (lf 3211577)) (node (node (lf 1812127759) (lf 1080966172666970166) (lf 1812127759) (lf 1812127759)) (node (lf 52232238784583) (lf 124809334456380) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676909) (lf 122058944790596) (lf 15906676909) (lf 15906676909)) (lf 3285391)) (node (node (lf 12416589993) (lf 9150566947541339553850) (lf 12416589993) (lf 12416589993)) (node (lf 9076798002144061571270) (lf 82472901722126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389599349) (lf 138546787041287)) (node (node (lf 11363716799950966136882) (lf 8855473100950141190230) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376054863) (lf 855766396733718550) (lf 6376054863) (lf 6376054863)) (lf 139105000128732) (lf 837764092583641132))))) (node (node (node (node (node (lf 286731) (lf 1026915279751774252) (lf 286731) (lf 286731)) (node (lf 93696104730989123407855654) (lf 9372062999808240975958) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967062742) (lf 10066821142) (lf 14967062742) (lf 14967062742)) (lf 14093884496544902529086)) (node (node (lf 3288473615) (lf 125351036895284) (lf 3288473615) (lf 3288473615)) (node (lf 11953940559313576148996) (lf 891790799799894030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608659657) (lf 8560081975002093977638) (lf 128108608659657) (lf 128108608659657)) (lf 3391803)) (node (node (lf 6375858203) (lf 125351037091894) (lf 6375858203) (lf 6375858203)) (node (lf 100949364644900102929465414) (lf 1022431477373730878) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523751535) (lf 120959567364166) (lf 8523751535) (lf 8523751535)) (lf 3506545)) (node (node (lf 368683) (lf 1080966172667281466) (lf 368683) (lf 368683)) (node (lf 9076798001593970114710) (lf 8191048001141289992206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852564533) (lf 102261024309255))) (node (node (node (lf 319495) (lf 8043618180232095678508) (lf 319495) (lf 319495)) (node (lf 94905178124558541550600218) (lf 9298276025712291807322) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600452128) (lf 127553416003606) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3547567)) (node (node (lf 7674638256168252850316) (lf 6443089972) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 5436416071) (lf 1022435873004388378) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 8560118009296671146032) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359055)) (node (node (lf 12013838499) (lf 1117012562409111606) (lf 12013838499) (lf 12013838499)) (node (lf 7583965201) (lf 1022438076188426328) (lf 7583965201) (lf 7583965201)) (lf 13577312605488510992432) (lf 3391869)) (node (node (lf 90673421238059478307651596) (lf 9372062984415078187066) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 50033349713947) (lf 101164599672846) (lf 50033349713947) (lf 50033349713947)) (lf 7986798647) (lf 139647037456462))) (node (node (node (lf 1646737) (lf 1144008871808450604) (lf 1646737) (lf 1646737)) (node (lf 11658900734477227950124) (lf 1144050653250650208) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9003074085041039229124) (lf 108861986488346) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211553)) (node (node (lf 6107389979) (lf 1144034160575987764) (lf 6107389979) (lf 6107389979)) (node (lf 14564335817) (lf 1022413883442593828) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 114361557975096) (lf 2056429) (lf 2056429)) (lf 3473755)) (node (node (lf 1368103) (lf 1117024657037197366) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 87970325725196) (lf 14698569923) (lf 14698569923)) (lf 974965) (lf 1026915282100977708)) (node (node (lf 11142328850567661961254) (lf 131948912312398) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1810525) (lf 120955809267726) (lf 1810525) (lf 1810525)) (lf 136905775456441) (lf 131950455947360))) (node (node (node (lf 1155085) (lf 8486529189186280128556) (lf 1155085) (lf 1155085)) (node (lf 12819243169) (lf 9372081032898448162936) (lf 12819243169) (lf 12819243169)) (node (lf 9076870067985174806694) (lf 8191210140623480274976) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244337)) (node (node (lf 120957017735308) (lf 1135039055815114804) (lf 120957017735308) (lf 120957017735308)) (node (lf 5033730061) (lf 138000520937520) (lf 5033730061) (lf 5033730061)) (node (lf 7584194605) (lf 108864402407486) (lf 7584194605) (lf 7584194605)) (lf 3424615)) (node (node (lf 3825541157) (lf 963872581281824826) (lf 3825541157) (lf 3825541157)) (node (lf 103367511432038939215151126) (lf 120955675049996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056439) (lf 138547525812276)) (node (node (lf 16174686377) (lf 8855419057754612645974) (lf 16174686377) (lf 16174686377)) (node (lf 6510338135) (lf 87970996813846) (lf 6510338135) (lf 6510338135)) (lf 2089211) (lf 1135039056553410672)))) (node (node (node (node (lf 1335431) (lf 1144008871808237612) (lf 1335431) (lf 1335431)) (node (lf 66524279136309) (lf 1117012562409160794) (lf 66524279136309) (lf 66524279136309)) (node (lf 139652943790294) (lf 8117450180428713984022) (lf 139652943790294) (lf 139652943790294)) (lf 140204310257855)) (node (node (lf 5435957261) (lf 139646432886836) (lf 5435957261) (lf 5435957261)) (node (lf 125357748953282) (lf 1022401787874983958) (lf 125357748953282) (lf 125357748953282)) (node (lf 136904835915977) (lf 891803990382575654) (lf 136904835915977) (lf 136904835915977)) (lf 3522875)) (node (node (lf 6375858191) (lf 138546787237942) (lf 6375858191) (lf 6375858191)) (node (lf 100949364644899552838074382) (lf 1022438074980466758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 118761215164496) (lf 7449927759) (lf 7449927759)) (lf 3424627)) (node (node (lf 12550774955) (lf 8486529196882861523002) (lf 12550774955) (lf 12550774955)) (node (lf 66526963769369) (lf 720654009731645454) (lf 66526963769369) (lf 66526963769369)) (lf 16980549861) (lf 1080966174210916410))) (node (node (node (lf 1368199) (lf 8855274919476792344620) (lf 1368199) (lf 1368199)) (node (lf 1126004372998078634) (lf 1080989262411497568) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876195) (lf 8117288053041151606810) (lf 1876195) (lf 1876195)) (lf 3227913)) (node (node (lf 5838659603) (lf 139646433083444) (lf 5838659603) (lf 5838659603)) (node (lf 5973286981) (lf 792721501991600160) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 104465416306736) (lf 893027) (lf 893027)) (lf 3490127)) (node (node (lf 8338730055520019054755) (lf 131948912312374) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 131955422724240) (lf 15235481688) (lf 131955422724240) (lf 131955422724240)) (lf 132507192074417) (lf 3506557)) (node (node (lf 130304007577765) (lf 1026938369496236110) (lf 130304007577765) (lf 130304007577765)) (node (lf 104576584816600607743361050) (lf 7674701296663068655630) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 16712130775) (lf 1117010363385823239))) (node (node (node (lf 1006739467) (lf 9298122878036193493036) (lf 1006739467) (lf 1006739467)) (node (lf 69823216705591) (lf 9150666049822886068324) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 120956614574106) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 120409073868939) (lf 136347495694388) (lf 120409073868939) (lf 120409073868939)) (node (lf 647243) (lf 15235055652) (lf 647243) (lf 647243)) (node (lf 2056431) (lf 972881979022753852) (lf 2056431) (lf 2056431)) (lf 3375457)) (node (node (lf 88859811120682653817520134) (lf 1144050653250650166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832836805) (lf 91268860657676) (lf 14832836805) (lf 14832836805)) (lf 974947) (lf 9060335668)) (node (node (lf 1450033) (lf 1035953265466703950) (lf 1450033) (lf 1450033)) (node (lf 8389402717) (lf 693636810013884438) (lf 8389402717) (lf 8389402717)) (lf 1121531563521933528) (lf 138546787385349))) (node (node (node (lf 94567664820362) (lf 9371972904725949218860) (lf 94567664820362) (lf 94567664820362)) (node (lf 12752191648) (lf 1022413881831981068) (lf 12752191648) (lf 12752191648)) (node (lf 66528037642343) (lf 114359947362336) (lf 66528037642343) (lf 66528037642343)) (lf 3424565)) (node (node (lf 6375612443) (lf 1144052852273938484) (lf 6375612443) (lf 6375612443)) (node (lf 6241787917) (lf 16845766704) (lf 6241787917) (lf 6241787917)) (node (lf 1024109) (lf 122058542137406) (lf 1024109) (lf 1024109)) (lf 3309929)) (node (node (lf 11342766245) (lf 9150548933142830039098) (lf 11342766245) (lf 11342766245)) (node (lf 122610110881991) (lf 6493929531958414721038) (lf 122610110881991) (lf 122610110881991)) (lf 2056419) (lf 9060483126)) (node (node (lf 3691421747) (lf 1026938369496318038) (lf 3691421747) (lf 3691421747)) (node (lf 52232909938767) (lf 91269531746326) (lf 52232909938767) (lf 52232909938767)) (lf 14020088513050675347548) (lf 1135043454599921784)))) (node (node (node (node (lf 1597603) (lf 94564442882092) (lf 1597603) (lf 1597603)) (node (lf 11511308765289750265880) (lf 9298185953719744233562) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690018337) (lf 8117504223624242528278) (lf 53332690018337) (lf 53332690018337)) (lf 1148555360443547838)) (node (node (lf 9731956877) (lf 102261024309300) (lf 9731956877) (lf 9731956877)) (node (lf 127008023060679) (lf 1022425977131155478) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 104464745218086) (lf 132506789388457) (lf 132506789388457)) (lf 3195205)) (node (node (lf 1318945) (lf 1026938369496236086) (lf 1318945) (lf 1318945)) (node (lf 5436465169) (lf 15235334214) (lf 5436465169) (lf 5436465169)) (node (lf 909391) (lf 122059750096976) (lf 909391) (lf 909391)) (lf 3375481)) (node (node (lf 837764100167843978) (lf 8855473085556978401338) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14564384969) (lf 8191075022739054264334) (lf 14564384969) (lf 14564384969)) (lf 8523817079) (lf 117656804573262))) (node (node (node (lf 335889) (lf 963864884029276204) (lf 335889) (lf 335889)) (node (lf 9224227823600260169882) (lf 1080990361923141728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 91269800181786) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 14362534022) (lf 1117010363385823284) (lf 14362534022) (lf 14362534022)) (node (lf 7047159881) (lf 1022424878290599968) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 8191345257408394657840) (lf 909387) (lf 909387)) (lf 3424599)) (node (node (lf 88255274414894044227608580) (lf 1035953265466703926) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1728595) (lf 14898978910) (lf 1728595) (lf 1728595)) (lf 132507057660081) (lf 3408255)) (node (node (lf 1062946280693907596) (lf 1144031961552699470) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610379350171) (lf 8191246159524894654478) (lf 122610379350171) (lf 122610379350171)) (lf 1144050661371723990) (lf 119853210615813))) (node (node (node (lf 11476770955) (lf 9298140892434703007788) (lf 11476770955) (lf 11476770955)) (node (lf 516151) (lf 9150666050922397696102) (lf 516151) (lf 516151)) (node (lf 108203214782563297027211302) (lf 91270202834976) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522861)) (node (node (lf 14832378011) (lf 1080989262411497524) (lf 14832378011) (lf 14832378011)) (node (lf 5302214667) (lf 1130507971215212582) (lf 5302214667) (lf 5302214667)) (node (lf 1859755) (lf 990906273405468732) (lf 1859755) (lf 1859755)) (lf 3514795)) (node (node (lf 126455112851590) (lf 102261024473146) (lf 126455112851590) (lf 126455112851590)) (node (lf 1810629) (lf 104463000387596) (lf 1810629) (lf 1810629)) (lf 811059) (lf 9060483124)) (node (node (lf 7583703081) (lf 1135033558256894030) (lf 7583703081) (lf 7583703081)) (node (lf 2072797) (lf 8191048005539336503318) (lf 2072797) (lf 2072797)) (lf 1121531562716496056) (lf 1135032459483644004))) (node (node (node (lf 647183) (lf 9298276000423524368428) (lf 647183) (lf 647183)) (node (lf 1597507) (lf 1022438071088152588) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 122056528871456) (lf 66528037642341) (lf 66528037642341)) (lf 3424567)) (node (node (lf 4228128783) (lf 102261024309302) (lf 4228128783) (lf 4228128783)) (node (lf 12249124504285802479628) (lf 16845832248) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16980517101) (lf 114362363281476) (lf 16980517101) (lf 16980517101)) (lf 3457387)) (node (node (lf 11879653541) (lf 8412697184591615311930) (lf 11879653541) (lf 11879653541)) (node (lf 122609976631495) (lf 7674521152677973508110) (lf 122609976631495) (lf 122609976631495)) (lf 1728691) (lf 131950455947318)) (node (node (lf 12483715234) (lf 1135024762163822678) (lf 12483715234) (lf 12483715234)) (node (lf 6376087631) (lf 828744798835245078) (lf 6376087631) (lf 6376087631)) (lf 114852565098911132447113276) (lf 1144052852273938439)))) (node (node (node (node (lf 565253) (lf 1135001672419295276) (lf 565253) (lf 565253)) (node (lf 1531963) (lf 9371981937213971415130) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 8191345243114743496726) (lf 53332555735073) (lf 53332555735073)) (lf 3285391)) (node (node (lf 11879456909) (lf 1116994970222805044) (lf 11879456909) (lf 11879456909)) (node (lf 8486466154191170060422) (lf 1044959918186889238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803241) (lf 118758396592166) (lf 136905372803241) (lf 136905372803241)) (lf 3375437)) (node (node (lf 1319057) (lf 1144031961552699446) (lf 1319057) (lf 1319057)) (node (lf 53331750412305) (lf 999913473130086480) (lf 53331750412305) (lf 53331750412305)) (node (lf 139654084813030) (lf 127557845188696) (lf 139654084813030) (lf 139654084813030)) (lf 3473785)) (node (node (lf 26941055082509) (lf 9150666026733141884986) (lf 26941055082509) (lf 26941055082509)) (node (lf 136354006221000) (lf 91268994875406) (lf 136354006221000) (lf 136354006221000)) (lf 8523800679) (lf 126452897726542))) (node (node (node (lf 1187975) (lf 1035922479140945964) (lf 1187975) (lf 1187975)) (node (lf 68723570810925) (lf 1117024657037197408) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 999883785980313626) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227927)) (node (node (lf 3825475609) (lf 1035947767908483124) (lf 3825475609) (lf 3825475609)) (node (lf 15638012103) (lf 1022438072430329888) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 7674737348549831868472) (lf 614443) (lf 614443)) (lf 3293529)) (node (node (lf 1026915284316102818) (lf 1144039658134208566) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1794259) (lf 78074720927756) (lf 1794259) (lf 1794259)) (lf 8892402629997261095088) (lf 3539327)) (node (node (lf 4228259879) (lf 1135026961187029070) (lf 4228259879) (lf 4228259879)) (node (lf 9224371956933029675162) (lf 114358739402766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 13872496543863466164312) (lf 1144034161180262490))) (node (node (node (lf 13624270987) (lf 1080958476085887020) (lf 13624270987) (lf 13624270987)) (node (lf 17114325179) (lf 9372081023002843512934) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 855771894291857440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457327)) (node (node (lf 1319053) (lf 1080990361923141684) (lf 1319053) (lf 1319053)) (node (lf 5436432453) (lf 1022438072832983078) (lf 5436432453) (lf 5436432453)) (node (lf 1941613) (lf 999920069864292412) (lf 1941613) (lf 1941613)) (lf 3457381)) (node (node (lf 3288670247) (lf 1116994970222968890) (lf 3288670247) (lf 3288670247)) (node (lf 52232775720983) (lf 8191291194421656813580) (lf 52232775720983) (lf 52232775720983)) (lf 2056437) (lf 136347495333895)) (node (node (lf 132503030833321) (lf 1135043453861691470) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825498701915) (lf 7010483406417541988374) (lf 69825498701915) (lf 69825498701915)) (lf 1040507) (lf 1144040758250029158))) (node (node (node (lf 9597698182) (lf 5234933812) (lf 9597698182) (lf 9597698182)) (node (lf 13624729795) (lf 1022401787338113038) (lf 13624729795) (lf 13624729795)) (node (lf 108807751456828358694338600) (lf 11006345252) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227961)) (node (node (lf 4228079639) (lf 1116994970222805046) (lf 4228079639) (lf 4228079639)) (node (lf 44535523106831) (lf 127558583386172) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484269) (lf 114362497499206) (lf 16980484269) (lf 16980484269)) (lf 3375473)) (node (node (lf 15637815465) (lf 9298140900131284402234) (lf 15637815465) (lf 15637815465)) (node (lf 8191327264458147414166) (lf 5903651735997144842254) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121131109) (lf 138547525812278)) (node (node (lf 11363716797751741530148) (lf 9298194958719975735382) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8523604055) (lf 891795194289553430) (lf 8523604055) (lf 8523604055)) (lf 139105000063196) (lf 94563234906156))))) (node (node (node (node (node (lf 548883) (lf 1080958476085526572) (lf 548883) (lf 548883)) (node (lf 93696104730989123407855638) (lf 9372081014206750490710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139652943790294) (lf 7674701301061115166742) (lf 139652943790294) (lf 139652943790294)) (lf 14093884496544902398014)) (node (node (lf 5435957263) (lf 131948911968308) (lf 5435957263) (lf 5435957263)) (node (lf 125907571876035) (lf 936826794463068174) (lf 125907571876035) (lf 125907571876035)) (node (lf 136905372803303) (lf 96768163708966) (lf 136905372803303) (lf 136905372803303)) (lf 3440955)) (node (node (lf 4228046863) (lf 126450682937398) (lf 4228046863) (lf 4228046863)) (node (lf 100949364581849158054887438) (lf 15235317828) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211023) (lf 122059079008326) (lf 7584211023) (lf 7584211023)) (lf 3539313)) (node (node (lf 3959791659) (lf 1116994970223116346) (lf 3959791659) (lf 3959791659)) (node (lf 1777753) (lf 84671925010446) (lf 1777753) (lf 1777753)) (lf 16980582645) (lf 102263641866298))) (node (node (node (lf 581639) (lf 837764095133827116) (lf 581639) (lf 581639)) (node (lf 94905178115550791936065562) (lf 9372063002007264231514) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12986944728738332016672) (lf 720660606801412122) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3383707)) (node (node (lf 1812127763) (lf 131948912164916) (lf 1812127763) (lf 1812127763)) (node (lf 5973286983) (lf 16845586458) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579047833768) (lf 101166881374256) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408207)) (node (node (lf 11476983971) (lf 1135026961187029046) (lf 11476983971) (lf 11476983971)) (node (lf 101553901350691461298454544) (lf 999917871176597592) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 111225344864161882050265136) (lf 3416479)) (node (node (lf 90673421238057828838834188) (lf 9372080998813587701818) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 104576584825608357357961290) (lf 990869989521588238) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 7986667575) (lf 117656804655190))) (node (node (node (lf 1646761) (lf 963864884700430380) (lf 1646761) (lf 1646761)) (node (lf 1564735) (lf 1144052852273938528) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 114359544709146) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244321)) (node (node (lf 12550627467) (lf 125351037239348) (lf 12550627467) (lf 12550627467)) (node (lf 15638077641) (lf 124805576097828) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 120958627840056) (lf 1941707) (lf 1941707)) (lf 3490139)) (node (node (lf 6912548903) (lf 1135039055815114806) (lf 6912548903) (lf 6912548903)) (node (lf 14564352197) (lf 7231862344203410636812) (lf 14564352197) (lf 14564352197)) (lf 958563) (lf 1035922481355735084)) (node (node (lf 11142328850567661961230) (lf 136347495694414) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 6510321755) (lf 122055320911886) (lf 6510321755) (lf 6510321755)) (lf 136905775325369) (lf 136347495694341))) (node (node (node (lf 9887652990688889487364) (lf 8855464070661142249516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416589985) (lf 1022395190134030348) (lf 12416589985) (lf 12416589985)) (node (lf 1908841) (lf 104464342564896) (lf 1908841) (lf 1908841)) (lf 3260721)) (node (node (lf 2214813719) (lf 1144046255204073524) (lf 2214813719) (lf 2214813719)) (node (lf 6241738765) (lf 999895880944042032) (lf 6241738765) (lf 6241738765)) (node (lf 8389501029) (lf 114361960628286) (lf 8389501029) (lf 8389501029)) (lf 3457383)) (node (node (lf 3825606697) (lf 8412679170193105797178) (lf 3825606697) (lf 3825606697)) (node (lf 103367511432038939215052822) (lf 122055186694156) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2023651) (lf 102263641554998)) (node (node (lf 16174686353) (lf 9150566962934502342742) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701903) (lf 8117306065240637866006) (lf 69825498701903) (lf 69825498701903)) (lf 2056411) (lf 1144046255808168048)))) (node (node (node (node (lf 1597575) (lf 837764092583657516) (lf 1597575) (lf 1597575)) (node (lf 66524279136297) (lf 1135026961187078234) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690051161) (lf 107762206408726) (lf 53332690051161) (lf 53332690051161)) (lf 140203773386943)) (node (node (lf 3288604689) (lf 102259816349748) (lf 3288604689) (lf 3288604689)) (node (lf 1630279) (lf 1022405086409916438) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 999890383050080294) (lf 136904835915945) (lf 136904835915945)) (lf 3244349)) (node (node (lf 10551960982613844508694) (lf 139646433083446) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1712209) (lf 1022439174492110918) (lf 1712209) (lf 1712209)) (node (lf 909415) (lf 8191345275000580702288) (lf 909415) (lf 909415)) (lf 3506547)) (node (node (lf 11611234443) (lf 9150611983537613340730) (lf 11611234443) (lf 11611234443)) (node (lf 12691792317210438467608) (lf 7010483402019495477262) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2072821) (lf 1135009369739460666))) (node (node (node (lf 1630343) (lf 9150422824656682041388) (lf 1630343) (lf 1630343)) (node (lf 1126004372998078618) (lf 1117018059967332448) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892579) (lf 8191075029336124031002) (lf 1892579) (lf 1892579)) (lf 3260681)) (node (node (lf 5838921751) (lf 981902372551442484) (lf 5838921751) (lf 5838921751)) (node (lf 7047028805) (lf 1022413883174158368) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 108863462883376) (lf 893003) (lf 893003)) (lf 3539279)) (node (node (lf 1351717) (lf 136347495694390) (lf 1351717) (lf 1351717)) (node (lf 16107839632) (lf 16846094424) (lf 16107839632) (lf 16107839632)) (lf 132507191877809) (lf 3539325)) (node (node (lf 792728653582860428) (lf 1080981565829988430) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 104576584825607806998102042) (lf 8191210130727875624974) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17114783975) (lf 1135024762902249558))) (node (node (node (lf 1812045835) (lf 981879283209945132) (lf 1812045835) (lf 1812045835)) (node (lf 516155) (lf 9298240002412830916708) (lf 516155) (lf 516155)) (node (lf 57731273252903) (lf 122056126218266) (lf 57731273252903) (lf 57731273252903)) (lf 3260709)) (node (node (lf 119859250946186) (lf 138546787385396) (lf 119859250946186) (lf 119859250946186)) (node (lf 745547) (lf 16845668388) (lf 745547) (lf 745547)) (node (lf 1958091) (lf 990896377800671292) (lf 1958091) (lf 1958091)) (lf 3408225)) (node (node (lf 92370185240710) (lf 1144052852273938486) (lf 92370185240710) (lf 92370185240710)) (node (lf 1810649) (lf 8191147079233580695564) (lf 1810649) (lf 1810649)) (lf 974931) (lf 119852807651333)) (node (node (lf 3288703017) (lf 1135032458745249870) (lf 3288703017) (lf 3288703017)) (node (lf 16980353243) (lf 7010456384819777716246) (lf 16980353243) (lf 16980353243)) (lf 1121531563521933496) (lf 138547525812320))) (node (node (node (lf 1171471) (lf 8855473077860397006892) (lf 1171471) (lf 1171471)) (node (lf 12752126112) (lf 124803965485068) (lf 12752126112) (lf 12752126112)) (node (lf 62129454243913) (lf 118757993938976) (lf 62129454243913) (lf 62129454243913)) (lf 3473717)) (node (node (lf 2214780943) (lf 102259816349750) (lf 2214780943) (lf 2214780943)) (node (lf 6241689613) (lf 1022421581366280248) (lf 6241689613) (lf 6241689613)) (node (lf 8389500973) (lf 127556100358206) (lf 8389500973) (lf 8389500973)) (lf 3359083)) (node (node (lf 11879653543) (lf 9298122885732774887482) (lf 11879653543) (lf 11879653543)) (node (lf 135804653084887) (lf 675618013457858574) (lf 135804653084887) (lf 135804653084887)) (lf 2056403) (lf 126452897726518)) (node (node (lf 3959857203) (lf 1035945568885276758) (lf 3959857203) (lf 3959857203)) (node (lf 69825364451415) (lf 8191147084731138834454) (lf 69825364451415) (lf 69825364451415)) (lf 14020088513050675347516) (lf 1144050653250650119)))) (node (node (node (node (lf 106663500660870) (lf 1026915279751790636) (lf 106663500660870) (lf 106663500660870)) (node (lf 11511308765289616048152) (lf 8855473103149164445786) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332689952801) (lf 8191291199919214952470) (lf 53332689952801) (lf 53332689952801)) (lf 1148555359906676926)) (node (node (lf 10805715087) (lf 1026922976333217844) (lf 10805715087) (lf 10805715087)) (node (lf 127008023044291) (lf 1022435872735952918) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899593) (lf 108862791794726) (lf 136904835899593) (lf 136904835899593)) (lf 3227973)) (node (node (lf 6509830169) (lf 1080981565829988406) (lf 6509830169) (lf 6509830169)) (node (lf 53331750412361) (lf 16845946950) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 127557308317776) (lf 16175194343) (lf 16175194343)) (lf 3408249)) (node (node (lf 1417261) (lf 9150620990736868098106) (lf 1417261) (lf 1417261)) (node (lf 16711885015) (lf 87970459942926) (lf 16711885015) (lf 16711885015)) (lf 8121147495) (lf 119855827861582))) (node (node (node (lf 598033) (lf 981879282807193644) (lf 598033) (lf 598033)) (node (lf 33539064504365) (lf 1117019159478976608) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731139018789) (lf 96767358402586) (lf 57731139018789) (lf 57731139018789)) (lf 3260685)) (node (node (lf 2214797335) (lf 1135024762163740724) (lf 2214797335) (lf 2214797335)) (node (lf 13490512069) (lf 1022425977802244128) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 120958090969136) (lf 909355) (lf 909355)) (lf 3473751)) (node (node (lf 125905692565667) (lf 1080989262411497526) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107619411) (lf 16846143582) (lf 6107619411) (lf 6107619411)) (lf 132506789224625) (lf 3441023)) (node (node (lf 1062944631225090188) (lf 119853210615886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610245066907) (lf 108861181181966) (lf 122610245066907) (lf 122610245066907)) (lf 2039929) (lf 119853210615815))) (node (node (node (lf 13624254603) (lf 9371927868729675431980) (lf 13624254603) (lf 13624254603)) (node (lf 8523341879) (lf 9298240003512342544486) (lf 8523341879) (lf 8523341879)) (node (lf 131407277777095) (lf 96767761055776) (lf 131407277777095) (lf 131407277777095)) (lf 3359023)) (node (node (lf 1269901) (lf 1117018059967332404) (lf 1269901) (lf 1269901)) (node (lf 14698504387) (lf 1022425978204897318) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 13959299132) (lf 2056363) (lf 2056363)) (lf 3375461)) (node (node (lf 126455045701766) (lf 1026922976333381690) (lf 126455045701766) (lf 126455045701766)) (node (lf 1098999269854691524) (lf 8191237151226128269324) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 679987) (lf 125353386082356)) (node (node (lf 7583703057) (lf 1117024657037197390) (lf 7583703057) (lf 7583703057)) (node (lf 1826911) (lf 84672461881366) (lf 1826911) (lf 1826911)) (lf 1121530463204868280) (lf 1144039658738401380))) (node (node (node (lf 79174434898054) (lf 9372062976718496792620) (lf 79174434898054) (lf 79174434898054)) (node (lf 4765294659) (lf 15234859020) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 127554087092256) (lf 66527500738633) (lf 66527500738633)) (lf 3473719)) (node (node (lf 6375612431) (lf 1026922976333217846) (lf 6375612431) (lf 6375612431)) (node (lf 12249124504285399777292) (lf 124808529051708) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16175177901) (lf 8191345268403510935620) (lf 16175177901) (lf 16175177901)) (lf 3506539)) (node (node (lf 12416524453) (lf 8486484160886587736122) (lf 12416524453) (lf 12416524453)) (node (lf 135804653068487) (lf 8117243010447808053262) (lf 135804653068487) (lf 135804653068487)) (lf 9224480056518695862450) (lf 136347495350277)) (node (node (lf 33538930286629) (lf 1144031961552781398) (lf 33538930286629) (lf 33538930286629)) (node (lf 8523604059) (lf 8191183113528157863958) (lf 8523604059) (lf 8523604059)) (lf 1139548161054703836) (lf 1144052852877934716)))) (node (node (node (node (lf 1105927) (lf 1144008871808253996) (lf 1105927) (lf 1105927)) (node (lf 33539064422427) (lf 9150666044325327929434) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287299617) (lf 8560280124589605617686) (lf 53332287299617) (lf 53332287299617)) (lf 3416479)) (node (node (lf 14026940557) (lf 1135009369000722484) (lf 14026940557) (lf 14026940557)) (node (lf 1035945575462789254) (lf 15234940950) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150666052579048063176) (lf 8191345251910836518950) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391821)) (node (node (lf 1335331) (lf 119853210615862) (lf 1335331) (lf 1335331)) (node (lf 6510223433) (lf 13959454800) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 122060555403356) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 33538393350157) (lf 9298239979323086733370) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794139) (lf 7305703364793423233038) (lf 1794139) (lf 1794139)) (lf 8523800663) (lf 131950455947342))) (node (node (node (lf 1384583) (lf 1080958476085739564) (lf 1384583) (lf 1384583)) (node (lf 1423171021246464044) (lf 1135039055815114848) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 134706081112293) (lf 10335256602) (lf 134706081112293) (lf 134706081112293)) (lf 3408159)) (node (node (lf 5972959257) (lf 1080983764853276724) (lf 5972959257) (lf 5972959257)) (node (lf 14027399365) (lf 1044959918857977888) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 8117459206319666413624) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067)) (node (node (lf 125355601207458) (lf 1080990361923141686) (lf 125355601207458) (lf 125355601207458)) (node (lf 1728707) (lf 8191029985643268849676) (lf 1728707) (lf 1728707)) (lf 1085498367919390896) (lf 94567060324396)) (node (node (lf 3288653839) (lf 1144034160575987790) (lf 3288653839) (lf 3288653839)) (node (lf 9224371956933029609626) (lf 8191327224318187470862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 13872496543863466164280) (lf 125351037239301))) (node (node (node (lf 11476885643) (lf 1116987273641721900) (lf 11476885643) (lf 11476885643)) (node (lf 17047216314) (lf 9298276037806919712880) (lf 17047216314) (lf 17047216314)) (node (lf 9076870068535266394278) (lf 990879885126238240) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506479)) (node (node (lf 1810593) (lf 1117019159478976564) (lf 1810593) (lf 1810593)) (node (lf 6241787979) (lf 15235072038) (lf 6241787979) (lf 6241787979)) (node (lf 7584194661) (lf 14764703804) (lf 7584194661) (lf 7584194661)) (lf 3539301)) (node (node (lf 3825541159) (lf 1135009369000886330) (lf 3825541159) (lf 3825541159)) (node (lf 48934106488855) (lf 8560226075896518934540) (lf 48934106488855) (lf 48934106488855)) (lf 2007267) (lf 136348502523956)) (node (node (lf 11879686289) (lf 1144050653250650190) (lf 11879686289) (lf 11879686289)) (node (lf 6510338139) (lf 7674566193072293806102) (lf 6510338139) (lf 6510338139)) (lf 1007707) (lf 1117024657037197317))) (node (node (node (lf 1187857) (lf 117653515976756) (lf 1187857) (lf 1187857)) (node (lf 14161600707) (lf 1022405085873045518) (lf 14161600707) (lf 14161600707)) (node (lf 108807751488355205487591464) (lf 108862657576996) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3277113)) (node (node (lf 6375563287) (lf 1135009369000722486) (lf 6375563287) (lf 6375563287)) (node (lf 52232238784527) (lf 811068) (lf 52232238784527) (lf 52232238784527)) (node (lf 1135039063399366828) (lf 8191327255104513048646) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3408241)) (node (node (lf 15637881001) (lf 9371927876426256826426) (lf 15637881001) (lf 15637881001)) (node (lf 9076798002144061571222) (lf 7010456380421731205134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121131061) (lf 139647037456438)) (node (node (lf 11363716799950764785700) (lf 9150666042126304673878) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8523604047) (lf 972859988790181910) (lf 8523604047) (lf 8523604047)) (lf 1139548161054703836) (lf 963864884029063212))))))
set_option maxRecDepth 524288 in
private def p25737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x389e323867d8e2619f2712c075178d388e37887270d4d1af635e86818d961a02710c33706c9387e2828d40845b15ac1164e1d8a0a180a70dc6f5097d386628c86109c2f16c43084df58bd215d40f98df5078538362f483bd0aea08d26edc61f0e4936962ef82cf09da376a313c6270e4617ba6a0c5df0da636946a04deb879623a26d2c6bf0c06189c2a287230bd9358639986be9a83177c1d583a9096a37aa664c5131af92d9e2ee8608846308c42f4875d8b1e358230ec5110c1108c646688e9079a36c41188e1919d908c670b823111d2233470c8db10c3a33b23adc5190c2d18762ed8db10eba1d6c12e88eb1112385463a873104ca098c3138cb919921b346d24231919a36c410e875f0eb6046470c823104ba23ac6a08c4f19c22024074823f178e1a44706861d009601a431b806716cd08c62f48c41046203a40c98e0d175d350644485a10ebe350462580e7016630726a0c3d11a82230270ac5a10c0d1b4e2ed87310e6a189c30f87230d823852311c6230da5386612a88889b4b059c212842301260ac4060803b1b4a085a70bc247018623a42ed8db104ba23ac28986090e621cd4313861f0e461b0406588c11c2b0eac1d484af0a9217b2709c5e90461384619f80169b6336c445a83fb115136c61eb85e91c2623041a08db1099e032c1e14db19b6223ac2d883d70bd23842709c3f51151384612e86188707032c460437d870615a41be4e0f8a2617742d082570c09383603b80430132025c10d82729c1717742f686611c1317742ce850b0c09381e21584549c0b05cc0b684469c0734f43014e01874e154c25f4db385ea36cc34e85531bff189c37784be9a6f10b42b18d371b1605cc22346c78c461b1a6fec5e9046537ee27683cb14b30fcc2ee8dfb0bda1c8c31386bf0e6229626fdc3f305a614442ee85450a92180c6f883a69bf31c9c3604df785b237d616b80169be70c4c17a4df1865e1b026f7c46908a537b66e587369bd7153c3014de9886210cc00b4de78b3e0fe430146a18e061a826f2c5250e4a1c9c37f4de39a661bf26f0c6571bbf1ccc37e4ddd859e17746edc7350c3e1b0439886270e460f2c2f68549074d37662828dd78bba18126eac12902ad374e21684fb1b31374612c88889b9f093444446619b561cc2310c42b097e1bc430f86590dc61cd40e584550606182a180c42b0d0a1a2430f86210cb21b8c37a81cb08aa0c0425f46258c4a19826e6c4530cb6372e38d86e49b9306240e24dc7830a074c0e24dc589a213341164d3b9a7612fa6e1c29108a9370637387030d6d36fe2d088889b7b1c0c37a4dbb83e208826dcc18903e208a26dbc58f079e17da6dac8eb0c0717743014db3874e0bd435f87330d3936c61ff88a89b5f026c03d4dad8d7e36ae39987228cbb1c0c32e4da98cba1c0c39c414f805a053a6d3c2150076369633f8da38df618ba22cc27905350546016845902a136860b68123027d00d6016816f029d00ce01a8033009e019a1b7c36b06de15da6cfc02f1b3536760b7816d0361366e13e82989b3317a40c684da9b2f00b40b88048800300140008165026536561dc84da9b271c843314d9186ee0dd42bb4d8f805e0af40244d8d885e17942d785768c971c843254d8b82da00b409181529b1300b40b781548d331c7c34c4d878452044c34287270c7d36162ed86830d16189c31187230d8e0ea41d58549095e17d26c1c24f00ea04426c0c5e309f216342fc4d7f843201226bec5dd0b4209643054d7b858e01226bccd790bea1c8c31386830e12088425d85589af312b42588559044235de386871b0d0d35d635184bf0c461bda6b9c7330d0535c62ee81f10b4208a46ab86049adf356c210432f8c3e1cd2194c329008a0cba6b6c311059a0bd2692cd25078535ae18884249a8b17a46a24d6989fa06d26a5c4290b0a13ac6a54d67899208b2697c42d088929662ee851105a6180c2a783a690df29644378d2f14a935962c38d638bc60f4c2fd4d6187aa17ea6afc2c10b9934be6978a5707aa35426aec0c50451356e69986cc821f02bc0874d518b0e35262f185fa9a5f0fac2ee8d511a921c8c31387311a5d35262ee88dd0b060f346a44d598b0613bc11e85ee9aa717746ac42258bba354c3138723044a1a1430f87351ab3181c3048545095617ba112c2230a9608926abc7351aab1c9c3424d538bba1a0c39882230aa2181a697cd2d0c1129260f7822090df34bc52b886f0afa292427c85791a9d17fe1ea85fe90df29644378d5184b224fa437c86f11b9353e2f185f890df29641f585950bba181c39886270e2a34bc52b886f0b82083449f486f8e62189c36b85e3070e0e244fd858f06760f542ff835709ba13e427e8283149221bc2148d4b826210f2697c3cd1a5d089611284b10bdd34be52c859507d617746a587230c4e1cc46974d4d8bd208b26a5c57b14b217746a4c4ed0bd9351e2ee86bf0d82189c30f87230e6a17b425586029a8b06341184d43818a06241d48557045135062ee86070e6a187c36082cf09e234fc2a983a69a7f177428981850c0a34f625f87351a771c9c3784d398af613b42f74d3783e6054a69ac5df018a0892699c7330e6134c62c785fe9a5f180c696c51113a134ae311873a9a530f042ba82329a4f0f04692c345002d348e1e783ba89430f8416682910609127e24f80470941) (q (ReplayFast.packedGroup 6 0xb3c1974e0183de07c44454def906221c440e88790b4207c4285860b040e1cdc6efc71b0ce936ce2f385e50ade15946d94dc18b0a1c3638d870d0ab136ce1c08def15ab179c2f28897912e28a44f083ed140d1dbe3a387890ede2b5259dc59d0a160e0459d837e9b2f37b43054b3b87ae0a3c3058ded08a12b5624385650aba174459d85e904c2320c6c4878f0fb61df41288ad49a4738f43444b3b8bca1fdc641476f8e8e12743b787890bca1fdc0f380489607168c1b18dc108a12b963908632912f225c1f78d22912f27a41fc89bc8edf179c3b787bb0fb91dbe3c4876f0f9e320a3b7c747090e17a42ec87570852119c3b787dd8f12320a3b7c3dd0f1e1f6c285859d0efa1e8c126860b0e721c0c3738609072e1eba3a3c7570f1215b42b284cd0aba14ec29c85cf02f6028c3a380491b2e00bc22f8ae50fb51d1e051855d0aca173c0bd85e50ada13342f480491b2e0034017845f03c2098444b8ae50f161f743ac876f0e8e04c411c824d18f52b9659d8ae1089e2c5a56ac14b15a91d5e3c4856d0aca13342ae8757092214ec29c85cf088e05ec0518049001a225e0bd87d583c204ea3abc789099a377c3ab817b093a14ea3c4c565099a157424d8539058a17323abcddf0f1238c42f48b0303ce1d5a3c4cddf09ae13342f4853f0a76121c3ea8b030eae027c0da87891c02225a3c4c2391c5d1d5e6bf878904721d5a3eac30f0bce17942ec84d70bd2294c50a89910faa292c024850b013e23640da8a31139e21ac0a183dd05a60f1c2788187046e2b246d9819d15c9377e2b2855d0b9e127424d8dde9c631f546414ddf9606377c71c8237047238c44354ddf899a17a43c48ddf1c6e012271cc4d71c5d38de29f80a104e538c626b81e104e603740da4e2f8eae236411d804919062014701c06b0369380611e8828954f2a9c0738aa09bdf100c59b4ddf8f12320a6dbcd550ce5368e01d8da30d751ac635c87130d611936389864c9b6b026c0244d2387e626ca641c1e703ca012246bc5df03e203146ae83a90d1b1a3434986c88ddf17942d7851b0c251b062f0824d1c29187e2d3861e8bff179c6db45938bc6163c2ff42318b26227411888eb09921314260825d045b08b430946058e361ad22c9ce310d82230430288e9098e13142c983d71905164e30288e909ea238c27c88d711520c4c28384dd085213f440481870bc212fc37787330dfa148c23488df08ce1bd43818739098613046f7828f08ba164c2d78db499070cf469146c1990622a2197c32f0d81320e6ef88b519060f5c30288e9059e13f4404818709f2235c21484f511c6178426e84c30982141c1898def097e0a3c37787330dfa148c233846911be16cc22e4ddf8c0a23a416784fd1012061c27c88d7085213d447185e109ba38044758e031152141c18984bf0a46377c3774e0399060f5c30288e9059e13f4404818709f2235c21484f511c6178426e84c30982119c23488df0b5e117414788a91bdf141c18984bf1c460c1267dc6d50d59320e30288e9059e13f4404818709f2235c21484f511c6178426e84c5098237bc23488df190622d470088eb0b5e1842641c60511d213d447184f911ae37bc23488df08ce131426184c11c2e16cc475845f08ba368414b829511520a341f98cfb086e320a6f7c60511d20b3c27e8809030e13e446b842909ea238c2f084dd098a13046f788b51c2e23ac28284bf0dde1ccc37e8e2f0a4537be30288e9059e13f4404818709f2235c21484f511c6178426e8e011bde23aa700c50507de167c7014def8c0a23a427a84f9098a130430885af093e0fc46904dcf82f636fe05180488d7f1a4c34646058c0a0f5c71b880909ee178471c8e010e561c8c39287030e661c9c35586bf0d9e36fc46082cf018a0eaa6dfc3d711c6233419488a90622109416685071a260c241da80e9188d181671b88091bde23ac71d8e010e461ccc39886050aa236fa302c4f711c614142f08dcf0c0938ee1e58e3b067a23026dfcdef11d6094c6df8e37101213dc4718def11d614142f086051c6e202427d88d70b0210a42f087310e6e1ccc38d87230e1a38042ac83351c7537be71b880909f6235c21484f711c6131426086170c22385c12385930b5e22d446f88890a0607c4057814b041237bc71fc6771c7b1c0c3734e3b898e13141e283cb0776230271bce370e661c8c7008e39879a23326dec4bf1b7a1a2271bc23b0d0638da6ddc5e1049a36ea71bc187111238d62f081f11c67092c1104e31859a22a2717c313115138b639886830bba18142a882209c5735cc3914e018bc213742f685f30b0208ec46b84fb101137ae19b83d9074d370e2f080c507be0eaa6d8c7270d9d359e0658d448d4b1ccc3524d318856370a378c59d0a16180a369c4d30ae20f0230fc0af0411182614884508bf3026403c438389ea17e2118c2310706144c2ee85e90c1223a4369861f0de20f5469846d384b6144c2ee8db11c5518266b382310186096c2898db10bba1b4c3044d679bd6380412d85130bba36c46b386f10c3e38ae39a86089c030f142f483cb0bfa23a2360c6c10de23802698cd311acf137427e84f91012235c1678185085212fa118cd670c0210241184d678ebe34a61e882338bd2349c1198d2903e637da2fdc5e90bf617f42b18d669c53368c01d4d278bd213640c881931a4d) (ReplayFast.packedGroup 6 0x9cc08a84270566024c6d344458b5209d62c585ce80a324fc0a4844f02c20514233850f0856251c2ed89170ee61dc405a8945063211142358473008606040df81bb037a24dc0978139110e206411e84ef03a211bc03b8d59017202b4395872300761c0c39986290ca61bd434187310e3e069c25f8a491c12186c02888fb1292002412e8275053a3392237cb7b153e2a847214077974a330403b801305390c662538c850632055405a804908de18bc3168cba8c5f29544a28beb13fd18b605a8155094e391c222c93f08d624dc2168c87089e1114657446f816a05542378a55128a34ac4ff446f88de02d40aa87790eee09c649f8473122e05a403f844f037e06f449a89fb04e202f40558be484e31dcc3b8803b0c5a18bc38986fb0cca19fc13849fb812e0a7c5db42718bb6076410982711ab208f439187330d061cc45248e0911f609744a44935853e33023bcc46f016a05543bb814b037e27ec0578e4916f51dde64485bb073a3272222c591053a09e422244718ede072a237c155094e392c6514319926a055405a804900fe2fc44a087770ef20c6465d846f08e2329c6528bf2863302d45f887790eee250403f81d5063214842378cc51832329605c8da6863302d43bc877700fe345c6658c250172369c18c890a97e332947228bf0994b32947228ccb04023092721c0771967016c02e84da926b055472180491c9a32cc65d8aeb08da11d449a859106a21112726cca51c9614840df8e491779392e0df8bc91c93025c1394e439c8602d4722ce451c8f321c653820117e539166528521198a080460c4e439946332c10080b51849336e61a8c5501d22e72652cca30a42326a642c155094e02d466d8e4297e33214652820117e1390e52b89471a56280266dc0b519b6280c4a58a5b1a57052c0578bec99b702d466d8943123611b41ce8c251a3a0d7c14f8d0899b7336c4fe80af073a28e41c48c1a99b711b40a58ca297d702bc0a58bea996732ec65985bb194d0d0e1a1801689a7318c66b841f19b5018e26a84d300c637a2356cd2b0d5939062af85670b9938ee2ef85e112f938e628983ff00ea35f471bcda9039538ce24885cc9c6313ac09881a29c5f177c2ee8a2884ff09fc017837c9c5b143c2ce860a9bdf0b3418883089b9b2ec40df8c949abf16246af84448baf36c42eb4db38b5a162c1cb85d084ff16b41be837f04fe0a6a6d8c3e707ba26f22ebc9c907e6283a2eac5d50ab6175a6d7c2bb05820a026d5c58b067a15da6cbc03f001a04fa6c9cc2d17c203ec5c94d778b160e6c2e646278bb6189a645c42b0a1e169464547259b621c92645c14b08a52b3e2ed8ace966f052c64545ef8bb617ba58bc42f162d2cbe2d487468ceb169c057871b0cea081a337c66f16471c0c32945f18bb617c2524c18914912c5e24385ab0dc92bd60e681c495db121c28b853a95ab0cdc1f783a8959f17bc6d58e2c8d571c0c3554a5987de180a313c6270d051f760fa85768f1317840c48e328eff07840dc46dd83f21b74381866e8edf1974344476b9aee15620e4c50f0b4a052c6e681c88caf1ccc32b4757959e00ea3a3c5190c251b9628b845e8adf10b42b746398dca1c6c354456f8b121244222455d8e061b72266c7130c5a00ea1c9c6db0e361ca2197c7570e8e0cbc1c9855d099a1f7429f45658e3e18e22aec4e7005200bc2ae85cb0ed615bc2b2470b8e4e1c2c2ac456f96462c5c17e8a8a8acb15bc015802f0aca0e043ca8b2f06be2c5a3b5c02b1541157601585e70bca1574550876b04022bd23b5c02d15c115763b587690efe1db41e48a5887271d1c3c483930aca15743b785d10a6e35fc5768029005a2a2c0df8ae087271e243ab8747065e1dbc29b848708ce16dc01e807f013e028404d83928c6718cc6c981d894f308e441345d9901a08e441943938b02139c21485d915da2cbc5618a79151602fc00c804d00420e4c2f6872b0e061b7421d843902c60674156803b00ce2b3e572862a87272cbc05f856f0aba0f1420d835708b22c5c15383930d731ae43898ac98c8e046a3b7c3970bce17942018b370bca1dbc470c8e107b20f6c1ee89b491c323844e583ed13ed23861f783f313551dbe2f385e50ede28443c7c9b707f2278a3b7c5e70bca0dec342c9eb07c226fa1bdc3e307ce26a2197c747090e127423387570f1213343b7853f065e17642f285e706f61a146d785d90bca179c1bd868502aa2b8454581bf15d91a1621487bb0fee1f6c285859d0efa1f3c0a583dd1b2e114a1bdc37b0092091c0508270865f0cbc2f285e90d0a092412b89a68d0b17942f488ff04a2253a1bdc5e50bd21fdc3c7824d0ef90cbe3a385cb0ede121c24e84670eae10d43c484d7065e0dec6bf800d027e06c21bdc4cd0a7e135c04f81b4865f10d40a1832f0bd21e3c3a48ac90ec90cbe21a8143085217942ec856f0aca0dec14f8acf065e02a456a868511da2cec4704ad590e22cec43c4acf8bce1794567868510aa21e41f988428d0b2b243424acf8bce179447688c307e622aa1bdc56f0aca36cc054832f07ae0dec56a432f841617942ec85e91bde13ac3428ac911da23842ce832e959308dc0988ac88d0b17a444f8131159d0cbe70081870bca176419782070ce619e439386930d0a1cf4110823711da142c305432f8bce17942ec8927129e24c4285860b078e))) (q (q (ReplayFast.packedGroup 6 0x1aac6f74b1383be076c02442dd92920b741ff890885bb24d44a2894904b624fc39087351bb61ce42ae85dd1626137416e89470af6382c5f584fb103217f44434beb928a24fc24f893708d610e41748d1696272c4c2c98946973f0b3c1d54b13926a25144a4825b127e15ec5894669807619a40ec4b2f88a606ec65d4b13925a13b41e68e0a926b36cc028468386820eea239c5871a9d0146028893f0eea1a0c14f890908e601d404c8bb68d071a0c48b462f831208a2316c17d094d178e04c807a815b061438140518eea01440568935128a24fc28785e309ba13e427e849f126e20642358185122e24fc215829f12120a4430482cd16262cba2f1c77500a202b42f1862f0c592cee64e844f1a012a1613c829c8c5f1dd43174935922e161c2d485d10b9e24d41fd8908926b119c48b893f0a1e10ac49a84dd09f213f425188190086061414f890900f60a4403a8609059a2a14597cd3b0dc524d61c389170a1e15bc597868312692cbe19b8b2e815b1dd4028893f122e25242ee83fd04b61c8439c80ad0b260b764a2855d127e143c21584dd09f213f424f8937103215f4235818508721c0c17182dd059e3444597c3cf124502b64a4825b122e24fc3ba80510b4610ac2c38d4f09ba13f440c8d3f059a2422055c0ab015a002431446218a2a1882581c5dd16750c0628a830095ab17846c34aa1849e350a524c5db1af106060c3818093f700a4721493588562c0a46bc24b11ad1dfe2f38d248ef3095471c4777885a357a0e4c42b039118262d18608845b1794116477389c23772399c5e11ab91c9e1268d708943143425047218bba38b238fc5e71b551c6e2f08a488e3313dc3bf47138bba2b52388c5df1bd51c3e0168d368e1314246e346fb849236e237bc5dd1c291b86162832a887310a421c445188561142099c01b02650a1600e828480cf006403340b1804602c20a6c025029904d600d81348527009c14946078bba181a229c42b08a51a7e393869e8db31c9c36c46d58e661bda34dc7330dc119c639986708c9f1bec32746378df618da333c6fb0ccd1a5e38986968c7b1c4c31e46938e261a6a33cc6930cf1195634986548c871a4c32146a38daa1a8a320c6d50c811c0e3818e1a8e031c0c38046ed8e361c62336c71b0cd91b6e38d86da8d971b2c37646698d9619a2328c6cb0ca11a56390869480131c7c00445598e22156237cc70f0ab11bde3848558897f1be425f46f38dee12fa318c6f3097d00ee318803a8c5718ac01d46298c5200ea30ec5dd0c3908862f082208453178411442238bc2088a113c5e1044d17b62ed85ec8beb176c2fa45f38bb617ca3b8c5db1a71182e2ee860a8757177c1d543af8bbe0eba1d3c5df074d0ea62ef83a8875b177c1d6443b885210ea21ec42908791d762188dae8eb7179459747478bca1d1a2fcc0290bf11b9621786e4865f178c19747318bca1d6a1c1c5e307051bd62f28e188dcf179470b46d3805a37520a8c16f02a105b60b6814e8d6b178c3ae4665885a381222cc02f08b1186e2888de682a700b40a94157805a055a14ec02f05390a6e017829a853300bc14c429f805e0a7a30ac5e50c29184e2f286128c2f179430b46118bca184230cc5e50c3105560168154877f179c1df43bd8bce0ef211ac5e904690f0e2f383c28777179c1dd43c18bce0f02096c43302590a06218828080fb00a403e4465885e119205ac02b016901ee014807a80f300a403c40b3805602ca223c42d088d1126216844888c710bc2314461885e118222fc42f08bd1176217845c845f17a411745fd8bb63562225c42d089517de2f185fc8adf178c2fb446f8bb638ea222c5db1c5d09c6279856e80ef179c3694051816a251c49f891700a201dc2378467088a251414f890908e60a440218caf02aa09c464b446f922e24fc30d829f121211cc03a8291008632bc5db84a3012a13ec2208b5b1032067463f445584ba23ea0c0c23b03010b7e71184be830303146c28d3480ef137449f89170b4610ac2ed80b51292096c23787310e661c8c332846708aa051403b89450af611ac2f6893709f6060440c80491a7e09c416f8cb080ef24fc227807688ab1ce438186e70b46143c21584550d070a4448446658bb624fc21589490b46143c23787390e061b9c3324653833e066c5a5405180a218bc28e41818bb6060409c86528c5f245c49f829f121211cc1fd8291008632bc68381550c1e325c0de8ce480a324fc028862f122e252412d842b0b46382439c87030dce143c332c6091211194e40c8d59110d18be2f2862d922e24fc14f890900ea0a445db8b15196601f230dc917127e0a7c48482911a1111be12d83fd1c590c661c48bc080a3014418c861b190e0554021846e8c3716dc48b87730ee202d40b48473008601fc0aa8c9b19122fb415980ab1b4d11ce48b893f053e242403d807505222eda237c917127e0a7c484807b00ea0a445cf40098c36002218cc051128a0c641ce893f08d624dc21684730b7611bc64e4473885a3224237c5911c09014649f8947089e014403bc077053e32ba03bc4670baa0e1c2db893f089e058448b85a30bb606fc0de844512920ff471687310e6e1cec399871b0daa1b3435a864106ce0d8c19a8337124624b403b82730bce045404b811108462edc06183c51b360f0203bc92d122e02ac3b9877100ee) (ReplayFast.packedGroup 6 0x37143094e399b5a0eaa717c1911a99386e1f585110c3a0c4470d8dee9c5b13ec2254e23831a353270dc0f508490bde03282f69c2f1cd46ed85ec9a23139c2c085ec8ccb016c03e44738b561992028c051125a34442394d658b5e146c3084d479a8e0e9c25784b50bda19843014bf188ce17324a4c01103e9245e233828f08b91996241866480a32424028894917e2245c1eb8d65125938160c680cb1bf935962bc85110b1625142ca8e150c050c5603a8bb080e701cc16683150611199622e8463098219946b2814e9bcf0cf41ab4dc78cc217ba6c8c125027535de06582329acb048c223405197e2014448bc58f128d01460288401122e24b41eb8bf10b1625141c485791aba24226b1c279053135761e68d2b0622329e653872c97e3014449689091ac6251c1948beb879a0c441e88d128b1b17bc715822286d70cec1ab41bb81ce302a028c051081210142f285af0a3606ec023829508ba1194164836b0ac232ca1b7cc6d18d60bf45cb436b80a210bc2c641bb97d6251c2c78beb128e2424204840500a20dbc4a2851b0b5e1794217836b00ea06ec22f845d1b2204a40a7804302e201ec5d28bc90b762f020ddc90900ea14545f589471246102420280510dde0dbc123851b0b5e179416983d7085e2fc4232828f1b220c340f586a71aaa3604254804302fa097403d8ba111f62e740dd873297e305cc0a784a9002a004409384f91ab92fae4848923125a1024202805106de251428d85af0bca0b4c1eb83c90af6145403a8bf11aca1a9c186828f17d611726b2cddb0bda139c2c8893697d7242403a8515128a15ec49183c900a210bc2328173029e0054008812717d6357616d84da97e3242403a8515128a15ec0288d5d08ba2fc42324d5d85a60f5c147830d1a03382c3534bf180a210bc0b9858d829e04a419d857688ab05cc0a7436b8a3616bc1b6836b08ba11940b9814f095204a42c68d8c86df0144377892d12460b4c1eb836f08aa251c2c38bf088ab01442c584548b931cb42f6445587921bbc2d785cd090624dc27385810bda1c8c6b08dc308a90dbe028851b0b5e1794217836d08ba11942e4848f06de3126094814e97e30b4c12e88fb1a92145403a80c5078a2fc41d5493f9bf20e9a028c92d1a220144239456f89f216342b74051925a35dc48b8c49128e014449f890908160a446f389450712371c70b8d011aca35726f3c909125a161c2d48329062233f415d82bd0b9935de62489471ae224fc484892d07ae248c20485b1078e3812624cd77128a24b46f389170712014405a893f1212101414883cd1891386634d87149893385c49f850d128a15ec1eb8dc71836357468c828b0b220ed46978c4901f62faa6e3c2bb058a371a70bc047008a363c1648d009bcf35dc4a2857b127e24b41eb89091bce25243788e158e6a382e6ed8d2a9bcf382c4964daf98de31ac1af8be49aef24fc4968daf122e014402380451212102c14885a91aee0b1c6c78dc69b5f36ac0284777892e1dda6d5c5ad0732011c022833b1aee363c65946f98d8e1be26b8c58f1ac5359615b84f91b5d350e2c5839b0ba131166ed871684ff02cc13f4051925a34440288473925a242419483111a2901461eb8051127e24b462289490de21cd46ed8d4308e6101c6f38d65128d350e49f86f10e6a376c39b86ed0b3a082c4a28887126e350c4918d371ae1350e6d28daa910f15f423585be88e70f5c49f86f10e6a376c2398923121224b410c88871bce251c2c38d43065213e427e8311126e20640a181311901379e44385831a5511ce2d6893f0de208646d289470b0e11ca622c92d127e379c48b8c45128a0e24484829f05220e746804c459bce245c028893f12120a7c14889090eea35fc05a807518222edc04b805918d6039c6224de7925a100448489231c2a251c18883c706520f5468944739bce11ca70ac9091c17100449185b107ae24fc1e48e0585a601d47028dc3075623ec061825d0c2613447094e058a1a2fc26f5c6050d8537566ea83aa9bcf13e41cb84a30b99016602c807c9bbb31dc63785bb18b537566d685f49b8f0c4467e4db9816215962b286289b5f16346974dab9b02251a2fcc0590bf1366e02c8078865b02841964d878b521842388c3c7059e1c426bcc33d07750b761e382dc9ae3251c6afc58d09f2350a6aec945127e24dc24f846b1a3935660f782289a870f4c2b74d3f8e6a34e66ed8d378af634ae1e68d2589da17b2250c311094134461f489089a1315ec665c4ed079624d46d685ec9983026c03d4cbb8d561b12657c0e908492cbe1b6839c80a32cbc0284ca78c461082597c3310142028c1394935866e0f2c16ec2cf074d0146028890907d224b2028c93f126a2514484892d00a224dc24f846b0622345a028c05105ba16c459789470b1a13e42b783c5125a242449a8ca6965f24d44a2857b0bb624fc2cb82dd00a2143c215892d195e24dc24f84e708d634842008909124601d41e482d3179217b403d872b013238f45978702995f32bc4968d1506222422657c591127e143c49a89450af624b402882dd121201d4200892307922fac2d88ca78676329c6978459195e32ce059838097d713742f68beb0e5532be1a683111a25329e4848075094e010c03d8311177932965cb80f116f532760ba8142990b05f42514c7f85a60e9a5f8c6c517d7)) (q (ReplayFast.packedGroup 6 0x111a6b1c2b71ac535ee0518d7a9e5700741568e289e5313f42af8d4e8cff38a42dd867f042d3c9e044804f00cd3aae21684331d553c96044809114e13b3626f8ecc91bb235423588dc9e4710b42198b0e946b28b45158475146928b6235846d14592ad621b8ab49e43023c3344b2d8ace15c4217843105360e02579cb39165a16ec5794f1f9e3e107c20e8b249e3f2c6c20d8b189e3b12f41d64f1b82f206ca365c6cb00753c665968b21083e2b0278bc2bf05193c561008a8e9e2710b421787c30f8211a43e24f11813e0caa787c49b0a712ca61ff89aa961f05dc09f478f8c0223843c74a9b961e2ca41af8a9a9e1b0b1c29b8d1c9e17032400b4da38a0a16546eb46bd804602cc5bd43919b460e3a10ac2150d7a0e42784c1f717553c1e27d8d2e9e0b02841954f0382e2054a717c1f31c5d1156232845508b93c0622581791a5d3b562be8ed49dff0284051826e9beb15d46fa477f89b206440c9877e9dfb0974398449d9afe012424e85d49df7078429d4ef98b42375a768ced10e29050e0bb81429a4f145c24385388a87371c30145418a8613042a0460988561822622c58707050ec62ba83b1076e349c11a45bd8bda31142de46d583da169c36a4caf86360b4c28384e1079217b439587230e5a1aac6b08623061232bc1d545c98d8e13842e44ef78802186277ac0af18313bce34d87229de31cac38085229beb0f0c16c8df494b3167c52c4ac9899a2b22777c4fb03693bb616683049dd7119c2914ee988ea16f2773c7370dda16f270cc6bf0e7a375a228ce1908a13b9628c86e69dc73a846eb4ee182f2050a76fc2c305193b761e48c7f0d8e1cb42f94edb8a9615142a485791bbe1814103836504160e1c2e84ed98a0a138c19185229daf061c1104ecd8a0a165423a8ecd1bad043e12c810e8db31b6437f4ed588ea10e2769cd331bad3b4669986029d9f160c11c85ee9bc7378c3014ecd9bc6148a437c86f14693b2e645814b0dd619e41044c49891e31242324ec9893a0122729c4a31ca612a2763c1f3032237f2762c1371d8713ec2234ec189e6129275fc41f1a353476051833296772cec68e4ebd813e0cc275dc2bd053d3ae62908d209bcb13846f24eb785521332754c4c709b206c204ac0951d513ad6221828c9d67049409f4eb18c6a019a029c053012a01e2757cdd71d5b355c1104eab82ea04fa6f2cde50bd93aa6029806c9d4f0d041bf4b2b8956375a2a8c55104412b6e5858adb089e2caa752c56b0aea0dfa751c189038d2a1615b8a849d431bb439b4121824204ca74fcb671ab7356c212431587a20c523bcc14b0ef13a7604b807a862b0c542044e9b81f62e3a18ac22d062a0ed474c469d8d4a1a7274cc25d045e384c2b584d10c251aee71486ba9d2f140426d4e958b2a181a35dc6bb07213a4e27685f29d23153c25a83a69d1f07b41034e8d830a134a745c73b0e5a3a265b38607095615142f64e87815e081a742c31112b53a0e1c38bf09d03165472d4e778d921b1c35f873b1ced39fe27e8d4e9cfb04c42c2843a9cf712f41144e7984b6181a73bc25316ce181c25b8551045139d612d8e709ce708e438d4e718a262d9a71dc4fd0b2508b612e8e3b045a353a737c24f03121cca736c0c5044d39ae09881f89cd3139c27788669ccf0c444534c8982963222732c2d30a2a0c32731cdf1075539860a5861e9cbf19e42ac4e5d80ea0b340e58625097d396e2f686610c0d396612c85a11b4a181a72bcd2b0e561aac50b89da9b8b0cec2d6839701660dfa239c58908e532462c184ef192109fe1cb8dab04fd185e12e86150c2e15ac6e24e558b521852729c5ab08c9393e2888d7c862b0c542044e3f8b66117a710c5a50296322c6f5ce3f0409324611e85f4960b10ac2d2870c815b145405649d18e2237ac1b2478d849607c40628229097a370a369c187047638d2269c0750a2a071a18ac3c509a60c54510878d143e13b42bd85ed0e561aac7298a0a862b134c37783c500a21e3418a80c50bbe062472786fb11ae28fc51a86890aa613b4167850f0e050c5637785e504aa0c5451f899f14ae38ec0a584050652276419d85b106222c1464886d30aed0c5618a89851c42267218ac2550dde10142d8861309a2384c6a680590da60c544e88cb3829632523c6c6ef0bca16a42c5861309a2132c202833b072e15dc2e68cb3057a0a6c00a81f501b2384a269c0510f1a282c5108e5509a6287a72ac57b1a561cac3558e539372285e03a85151bdd134e12e8979031207c4307860d048e162c26989e5015e285c3438e511c69285e2d38ddf0c0a082410381450296082c50b85d108ca0e1c147836689a709744bc8a0b1b660e5c194826309a6394611c88be8f1b097423783c500a21e344c280c5059e1bec34683aa8f1b0974028878d1c9e267a3c6c0510f1a393e06286fb0d161b1c1678dc28f1b0974710878d133938862bd8d2b0e561aac4ad83111c911e3612e860d048e01442c5878d12d602bc2d389350d86377c3028e21070e1744105820703da226a3c6c58b04ba1e3430680511b660cec1cb8dab0652256c130826309a617346bf83111136119c724823d0d5220b46e5806b191602944ca807d12923632726c0af1c41392e26c81b49c930b4c03a85150611391e0f882229c8b05c40aa4e4385a6275a116c4c1099208b271dc55b0ac6) (ReplayFast.packedGroup 6 0x3b4e27b853a96572cac11046d384761b4c595ce2b0be912ce28b8ff6895b2cac25684b31da617b2815c4fd0bed1b6623a86d8a0530ffc4e24f818a0a3e02813c51b0b5e3eb2812c66d03f1408e41385fd112940861e98d76a03f13842f64e5d84aa10ac72e501d819610127e4c23d1f91406e12b8fd2a03307847c94ff99ff2368a803c24d03e20eec1e083d70186401c303501787a63fea80acddf0409404e39b860aa0230c4c4aa4917859a148c48b83048c371c8c699861b1205296652c86b68127096447a40098012024a691c6bd1a46322a807c23d1b8d1de60c287789fef13cc7fb500d858e0caa805c5051c2d39760a58e5c9e3b3c7411450098bc2061c7d4c2cd1f51401e6ab8228a00b05cc0aa44538296114a801c4bd09721dac3994b2b8bb61c2c38687350e522caa800c24b03e203147d74fff8b2a387238dc24f0e353ff61298ed69ff713d42fb4aad83a62ab27fcc7351aaa3b5a7fbc4810a753eee1698fba9feb218c11e88d08c2b101430a4ff38a2227227f8c4d103693fbe2798d2e8a871444277854296572cac2f64fed81920b641e14feb92aa3fa628883ff0c053f9e27b81b49c6f38dc6eb4fe588ea28aa2f8c2390be13f8e1278f869fc327241898a3e9ea73d4c26786e69fbf133c7ec4fdd91960c4c4524fdb88023b927ecc34108020f0a7ebc0cb07a637f426c83c09def16c477b46198ad618627eac72d1a493f4e2898dd69fa334cc6d14b2987fa2ca27e7c50509c2371a769ced30e4537c66f88c7e9f9b3f341ff83f7136d3f3650883f5139517c62f8871a9bd32eac07b8c6286fb0af41be40cd819a37a27e5c5b108021852373c4010dcd3f2603a8baa852f0a5c22a4fc78a3611726bacd751eb93f1635082f09f87119c10585d29f830acc2664441888213fa743c5a71d0d3efe2d5845c9f7b0b343814fbb8a2a1c0a7dcc02d005e11927d3c5031f4d3ede0a5870888a7140c236859708a53ed623685970b7d39a628385248fbb00543ee46d99cd21b6429143ad8d0e0eb425c870c9f67146c2d7845e9f631dbc2694faf8bc21b0c364870d0d7e12ec1144ea38dfa195c7514fad828a117a170c2e10a513eae2d986e49f5313c43814b8d971a2f6c0848c6097272e4c5f0810918e12dbe7d48b6f18053ea607980ef17513e9e23685248eff1dfc6fa8dfc9f4b297c527846b14ad296e23a8a5a98bf19c438a4c018a1214925d3c5ab08bd2b9e5d38c5f01de3002556c65d09ca14240c287031a922ab407b8ae69f47119c097844688fb0acc23e4297805e0a5c00b445188a216fa34dc69b0df9383670684d9077d3c063bf8df50469381e2258f010275296671e8e06927f296419b83ef127e1cd27d0c1e11f3f13dc29f4f9d8cba19da7cdc0b516f5016e02d8dfc9f3312dc6eb443b89ce160421d4f979f2a3c2c1df82d9002d3e561a282d7077538e616783cb1c7234427c9c4f7031a06c27c8c5a90c2537ae0a58deb1f1f11ac6454f7b8e4612dc7bd4f8d8b0a11d47c14dd5859e0f2c6ea4f8b847a06140e985fd1c6219543974dc79b8e375a7c4c4e10b0616546d184750e721cdc39a855d0dda376c21d85bf03ee17ba7c3cecf1c5639ca76bc1ef046e3b5a7c2c1cd041609aa7c1c20d0b3616fa72ec5151cb902ae01180aa8c43177431046e388561b8a10ac0c104293b2624d8ec8960710ac5814d3d8bba34f270bc4e11c2d3e062708f80829b05840a64edd87b63b72624c56b18912a862f08aa09c33168470c45438b2a150a087c3fd021d3b2e2d28eca995f0fa46574e098a36382277cc5051df13dce05d8f729edb05f47b64f5982f63d6218ac3d706293d1e1f58cc8910f165c4434a1787d2285a76ac1791e8d04860ad81209cd3137c76a46098a1a1822727c4e11cd11bee1ff8e4e8d7b178437d44c580421af2197c4c5065d05b6091816c88b30adc22c4e19849a38646dd4e098b5e115269ec42b1a7a382270bce171df13e066e38ef89eff36a42694e4987ea39222f8c6bf0e5e17c27bec5a90de93dee6b982209ef337c43054eaf895612c47574f7782f60122158c17d0951024e15880930c513dd62c884489e8f0b0c7a34f7386be029c05844638b66118a7b8c023017613327b7c589088d3db629981ad03d13dae04d8d9a9ed3030426646678cce19226bdc17d1af5017e030805f09b52dbe07b8b6e9ecf028c0be853703d13d9604d832a9ec713b416783cb05e136de0f882091b6e08827b0c5b10e8d3d7e0638de893f702644fd4f5d859a0bc27adc2b905353d660bb81ae9eaf01141ce4d498a12071a2c3cd490bee161c118410f821e190c39e8d7c9eab1cac2ae843c9ea70d0420083ba9ea30c6c03a8bbc9e9f138476745438af6150a393c1890e4d33fe5df8d0b05fa33fa7a6c51708b93d2e1bc80b488fb1b2c23e4e29803a0aac7144f4985760122516ca2d10dd14c628f832883730b1c27d8531095106be0d784c903713ad61618eb49e8f110c2524f45857a0a627a1c17f00913d061e88f3f867a0f0279ec09700f13cee24884f30a753ce60bc8d8e9e6f0cf41de4f35858a0e7275bc0271d6d3cce09281f49e63002c0244f2f858a3c1213dc27b05191b8e38586e31c0d015e50483cb1461015602a805709b51a062c78d488ca30dc405a403b80761a04109414d804a0aa4227803b0ca20532796c17f02ee)))) (q (q (ReplayFast.packedGroup 6 0x9844ac898d093a160c0f68a170a2a10a481286a71a7620ac0c184f71c0539362d489350b4e02bc3618ddf0c0a39341c385d11132082c747509580be033a849c0af184142461ff861ca11f0bf460c508d93361ad44cc8dfb12b13d0e1638f42a1172f1c0778c22a1130f8c2cf8e1ca10f0fb4665508587de332a841c5950c0542062c884469c6716442d683971c6541fe09581f4a0fb0cec1cb837ea0f715242f6412782de049c0a750798d560c3283bc5df0e220cdc37c50758e5217ba812cc91047a04c481287289fab1b1c7ea443b866e0fb463f439388760e4c68850738e021a22823c2cf0e0539f62cf9046961f13ac73e4125824a2c3a838c2cf078e0bd236ec4eb1cfa04c436e506f8d56285a6dec1891b7a1e22832c2c71ec9417603e8bbaa0b7285c82cccfb0d1541360c48fb11ce53f1e2d78fc689771b0c364870d0d7e12ec1134f1d9e3a2fb2816c23710f13bce2338ef2a03714647d048d588da11ac46a500783e2092c07382289ff3141c4f046d389de1b4a6bac2cd1ae935761f48d5c9fe7097c6754fd38646344a7d4c1371d513e0e36784209de7141c18d85229cf70b3416f4db18a36117c7e38145051e072c1858cfb0cbd2c9e6888ef31f1d0eb612583ac8f1307c43c44b1d831208821d2c2b507210e8e13c828c860b35546fc8e7a843f164478341fd8d6a087c1d181fd1ff217840f88737060a10a42cd857d0e1a3e0c275824d0e6a35540c382290e722c741d287030a223f4a58ecf83030e178418284290e7207f41d186b50f1a26f2182c7351f06061c6fc873903fa0e8c10f86b50b6e1784182835907c60e243888601080626f43c68311164e3cd458e43059f0607c412687351aaa061c0fe83a30d6a0c1439989e8860b09347c181fd0746087c35a859b060a28541e39059139d34f62a982dc860b07c412687351aaa3e0c0c3822903fa0e8c10f86b50bc236c47d48fd309e21cd46fc87390d5614443c68311059a34f42a9830505ba0a3c8168a1a9fa707f435a83a31f0607c412687351aaa061c39989bc9f5336c40c387351bf21ce42f083291f5226f44ec82dd0a0a41920fec59b03fa3f4a7dec31b0a513ea63c68311163d3e6619184e30a5107f635a83a303fa1cd46aa8f990d7a030c1e88f3707ae144c39c86ab043e01d46f74f99849a416a7c1c1fd07461ad439c86ab043e285c4214d6b8a0a148a3c6c5111f511c9e1f38d6a83fb166c35a821f074607f42bf8fd30e721aac7c141fd8b361e347e981fd0b360f4419e8f990e4e1ad41d18fd31f7a1ce27ccc4bd20dd1c9e2cd8fd303120f4419e900705b21cdc6ef824d03e2166c1068727040e180410e825f00fa03ec5d841fd89f607f439c86ab0746087c35a8f83942e22aa0fec7370dda07c40fe478d8746087c35a878d0a9215fc46183dd0d821cd46fc82dc8f1b0e8c10f86b5049a166c0f8901b0e721cdc3558ddf0dda1e3428988c3041a3e0c10285c108ce05140a58389143627a42318db1137a0a3c776c3111dd91e362cd821f20361cd46aa8df91f321e327decff311b13e661d186b50b3607c47de84fb1f32406c39b88c30dda07f62c8820d1f06119c223812f03f93fe66d886c083fb19b40fe4fbd8d6a0e8c2cd8f99142a406c39c8ff3059a26f27ccc3c7043d0e8e2bd821f049a166c1d14f8d87a23cda540c3dd0792396a1d1c4ed079a0fac72d421f8d6a09340f883a31b461cdc39a866d0dda376c10f820d0afe3e347fc8f8308ce3d3c4308a3109f6164422384ad825e07f210fc6b5119e09341d1857b1f0212b480583c509c21c9c10f824d1b461ce4282851f0b36178445d833d200e0ca41658fdd163e1c0a256c1f10b36093425643a39f3215ec126859b03e20e8c5404e7b9cf60eba540cf99209a08e445d8f99209a08e41e8859b043a180412f833d049a178428981892036401c39c88a505b201d403e8a8109da3ef27ccc6b51f3228fa7f9c42909d241a27cccf99018a1c9a1d0c3a10e193cb6796821a9fa709347e94f998d6a166c7cc8a0f10c20cf40f083d11fe641740c49006a0bb1f3c75481371bed3fce35a8a0f07a2166c1268ff30e720cf4518842909d241c27f9cff31bad3e6635a824d0b3627242888dd70e6a355482e44ad8af60e8e27683cb1cb6349425683a30e4634cc6b98f98a0e30624834906f8596401a836cdf920d70b3c1e38dc2a0d3178428981890e05419e2bf8f82a0cb154c1d285e1030e13943815063850641861c383569dd315f4774505fa0ba218282cc511209237c482c8738a0bb3b5c4674df1a0920fcc6f8505b90863b5c45550598aa6402282bc0af13d141566fc83aaa0a7163c1c1505187121082827c2b5099912d635f873d0d161b1c19b83ef0c1612d41d7504d8b3615ec6dd504b87ba0b72766c3231d99412628883f30c15411e28883f90c1536ee0f8824d1d5e17bc6dd9032a08b131c267853aa087010c10d5041835206b426d503f84be09ba7cccf99045140f601a827288c3145c230503b9ac6118222ec4890b66145c14a845c8e4f144c3934e8d83a63a32777c18d1ddd40e603a83ff175d40de03a8e64a06b08347474fdf9fbe1b9a819ceaf1b8d36ee39184b71ae636ea818c0af183540be0c48b2a9f5b16cc7d6502d8a2e16cc240845c9fef07c41144f1d81ce31521d6c1f10bbe031480083ad1e39) (q (ReplayFast.packedGroup 6 0x261c2768f868de701ac0d746e5a13a1c8a365cacf0d96152c75646cb9bae1514567447f8282261c35a8a4308fe08e4466447f8d1605044c38789125d111e2a5822685ef0f2c2fa4235885213a416686f282b3119422f827d1e8905063e582f710be1c3c3b98ec7125e0564522825d045a290c0a088cd18f608f459b415985ee217c4978159146e1de44e341c582fe086a0acc8cd0ee63ebc39c865d0aba1cdc17b885f038a28bc214892f0b4217743e581ed0b0a2c3c386846702b208d42d989f3066e34a450642358e1e0bdc42f86e5199d05660e28a2f0b0a0bdc42f84eb0ee63ebc39c855d026210f458782af125e07b439b8ddf0cba11342d08ec70e1e1f243e38145029e08d43848209040a0564038847f01721b2a0e2c8cd0a263ebc39c8d31038a073425941c589e6120432e8b2305ee217c0c2870f038a0514372855b0706111c521812f09de08f40d14d319f5e1ce432e82f710be1c3c667ca3d1d1a271a63dcec7045e384c2b1856b099213440c98e0708aa09e400b4235925e168428982f710be061438781451c6d06460f9819104691dce3b980cb14192fd660280ef17552e8e5d180ef17e92cde51b8157166d1dce3b98a4504ba08b452183cb0e1e0bdc42f80d9199e08f4466477387ee1ad43b94141945e38bc38782f710be23340a0823d026231ea3b9ca430e1e369430e89c68a1b1434698470f84aa24ba1d0c33707de167c6a342f785ee38ec52142f7919a24bc2c18e5b145e13ec0c687cb0e1e291412c83a1146e0bdc5068d77078a402c51e81e101c606d217bc5a11cb628bc27d818d07ee39e439c86a11c7a322c2c8877308ce28f469781e1050606d427682cf07960bda1d0c92f0e1e29142d083a11c0a28341fb8da51cf11dce1fb877287434084497870f119a07b42c187cb0ad607cc11583a1141a2cd61e88d76874324bc52289c70df61ce4355873700ea0ffc2d082590bb60e7c7328409051e42a451e900b166a0e846275021925e1c3c52282591a8a032c50683f719271024676470f925e396c51784fb0f9609747118d451c5e031c00b9021146e1c3c12a814b01b235140658a0d0796324a810c25d1c5e146c6e9827d1c11396e3e590af141a396c8108a429cb742bc50680cb215e283449790ad148a09642d084e9119a16140c687cb1bfa37d411983d7078a396a857c92f215a29142d083f71cf238ec6d28a42a15b063412e822d1c26290c06180cb141a38e4819c3f5138d3dee1e28b9e9d5f3abc8198f7b0bdd3676125892e8d0b2384342499588ca265422f4b1d9c562c721f0c3d907c226f20aacd9d02a93c865d28bf901de316a713c5e11c4d0ea60628e6d0aae0ea2747c337018a0eba528c70314a1389e1fa80c505a63a3c34486c51c4e39ba31fc3e90c7d39ee28a8d83885213a473d8dee8c7f093c06282d30c7e360c34486c52159389e2ab83ae9b07045c03a851505a6093c0c485e1085219743558e8f1c4e134c0e58e4909be057418b8f208c7f03141698d830c7e37e46aa90ad875e155c31750ab81963a62850c0af214142a628b84549c4f10a47134efb89ee3bea853c65d1b914296051832a860f01d418350a387d226fa850c07516f5427e1f383dd12a542766998e0ea137257c0fe890c9c4f13ac0564213817a046c71382129dd3134c4864ea18b2a3ffc7508ee8a0c70fac73a50618e6a376c7f9c3cd1a213ebe49786fb138d3de628983f71af93a5e0c28d3a8aa32d9c30384b70aa13a3e0c48fba9c173ebc1d74e0384ba1d1a6fbc5a10c15373e39c8e7494b329641b4432583ae0c942944dbb8c0616844a54d758a0a2d9a66ac18515ab074c6a441c988d20722550c0af15a924d61f8893494a31cac688499ba0de1caa4ccc5a11b75265e6b08d731541265615e81790951263629984da9307034413949778296095464a496999763922389c3ef1ef21c4a327c64f0d212566236846914a123e62c585d08f1716243c548999a6639f2415c4910a811e2e28c85a91b9d0bc6365847e85973ffc1918d6e8307060c2c789991306162c4cb8d370e561aac50b89588307380c4bb83d1067a260c3c588f9132a0bc44158e3b13321384165818b030613647cb83c107ae3c2c2848323079a25a41ab83870842226436785831c1525a64c183cd0bb60a0c144898d085235d44ac42cb91f22654178882b1c76266427089831c0625dc1e8833d06460f344b4898d0b023444395872d05961574380862301ae142429481cd036a06bc263812f077610f41eb828320c210824b4c9831c7626641e6832309c2380c4bb83d10bce1e2c21684fb1132160c695872b05961c0406b81b7036a04dc0e68df71d2e14a2178ce8f11f226544c183231c0625dc44c83cd07a208f41948cd485971cb4311872b0d420cf479b83c107ae0b2c210906305e123e6701897707a2405c4cc89831fe6266c28c88f913060f3470189770dce25a405780b5184142660f08fe69fe70f34300825b1fe5423606f83569c07380c8465097878e3a2e6d28e8b0c0e1b1c2a7904a9c07380c4cb898312b20c4472486a71bb634dc747c6b51331380e35a89991c0626544c18959113239362c18cae9b9f13cc2488f3b0eee14e46e785ce8e4b1c942124e038eb6091c2c582cf13060f1c1ef85df0f161ad44cc88f909da39344b483971b6638cc6d588990416) (ReplayFast.packedGroup 6 0x159c29b855f0ba62bc414e842f15e6250448c8adb06be2a545448a828407054c5558203153e080456f420382a609941014af18ace15c45788380960f2c1c53b408d94ee02345908f2f14ce2b02583c08d16412bc615c8b2c95a30aec14d4a898052159c2b880df0656271c1628ad094cf2a24044808314ce33047924a898106014c5444aef885e10c47ad4537858e14da56bc08f023526765838b2513392b461c0840495972cdc568499d960e0d544ce416382d2058c0b38acb1e462bc251ac35f071d2676583842d08623b7c5838c8b133a3c7c26584c314692b46013802515ad28de51b8b0c946b39040a08539146a2ce2101cad104062bba4cec99d15823a7454446d989be1b62592c42d08620b041464537885a10bc29b4a9b854e3da229bc537190928de592835f153126760378b07133a2b023fec88f115608ec3fe499d885a10c41468041146d1e3e59c899d16410dee1bd878e952b2a6c681835b06ba2a52681cb0b06c22a5a67ec5670ae200ac0178380946b10b42178a34853b10bc218829c809f013c0458066800b00140334a7f8b0a160c435497f8ace157c4bf85ce94f729fc07380e914f5080e1018a92930f132c261853f01423b220b7c567085a10bc2af89870b9d054e217843302de054a555caab156129fe54780fb14fd333e0f88b2b830e2caa2ecc5d9134e40b44764a9195222a742278a9495573c545554cbb8296060a63dcc7b156d322e21684311e2d31ee555844f157d2c5658a8b389777139c2c08f551a212cde21784331e052c5656f844f16292bae59c8b07086e2b32567ca3d157d290e26a857314852ad632a81a695470b24551487382fe21ca551c17d0ee52a86557819b156517662ec823d04762282546ca1f148d29f65468a7d01de2a8a3e4c2d30f9129862b3855f0ba1297e29b827294ab059c04781d8949b13b41e685f294930ed42044a458b76369a521cf5f1bf928f655a8aa8946f03740688062945f0f1c5144a1f87960f345084a0d82f23ce41648e52938f10cc21889c693ff2b34575819d14ed27ce216842f008a010c25149d78646218a4e3cf0b00ed26762908aea8cdf07bc2c28187026238c433781f8930f17441648c8492ff159c216842f0abe127c0b989458ba20b24251492f83da0812471c2c5066121ce163877290bf1324268853a8fc70b146da47e198e6346420f8d128fbf32c4640819d16c11e7e20e841b1a191e361cb85cc8c730f7c1d54609894218e4304470f89da15ec2368ef11a491ade6878bc305fa340a181cbbd060633f2305cd151a0e0bf45e345ff87923e0c27ecdf91bb60b742a484b6896b144484144858a3616bc7dc43ef890e3efa1c5c71112f242244bf42d589de3a5a0a4c171029d02ae0a480ab05a90ce63cf801685ab0b541f5902885ab0f5c3f382d4863b322c0c14149815626841ff895a81570ce412e831d0156032c0a440ab81560fa41fd89f0815702ac1f289ae81570f5c3e280aa863b0c747e5896a8673256c1f48984863b0fec4ad43179aae18ba186c02f1e910c2e1ef83eb144d0026004899d096a287c3f1830b062a35da185c009133a12d450f87e305ab032c3bf40ab81963c02004c00914c205041f5825307de0b5425a8a1f14be0f444eb8141065202aa16ac739096a287c1e7800914c217842ff856f09fa29344398429030e182a168c61f1f3a072a0a4cfd9099e3bda0a3c1f1154102ae18883cd1a25002612781890bc212d450f8141001229542d7851b1aca1b9c1eb89d70a2a01d419482cd0622360c6f78db1149a1a9c35784850c4a072c0a284650532004c03e8a871a7613b46c08a5e801305044eb80750156002483786b68157050425a8a1f13ae0fa420086e7099e0ca47ec831100b22eea004c4b5143e275c0c4824f0f1a051c0a4870f0cbe134c03a81410a1e10ac2f087e10fbe27fc2d1829100121a9c1668d3b09ba13b42ff8a5e80130fa4185830d062e0c7416a82d101560da41b3833907160022387c9d70e1e05023c6c9d700ea050428781cb0cbe1c3e67d8a168c171e344eb44b58d6a050425a83db13ad12d652f88e30e1e21cc25a858302820f243058239133a063412e8e130186390c1d586c70e5a12da305c1410792217c4ce818d04ba384c0618e430c160eaa42fc58302820f240f780c51b0a39b42588dd48e1f238c52f814107923244395823d09de06144eb85df1dba154c7dd44b594c212d46d283ee8e1b35842a98c7e8c1736b4749458789de403a25bc3cb1a4910ee169843b19760c3225ac25912890fbe30e89d684530fbc19b84b5060a08a439a84b70c15143612481f11b923e14102429d85720a7227cc54b0bdd0f4e0578db685f3168c286414185f228340a089870e1e13e452183d3205615bc42f8a2f0e1a161c0f785851dae04c4466c6870f9719b40ff458785f2283427c8a4307a6161a386c2370b0d17de2b483b70c2113e6466870f0e1911fe76b8d571cf90be64e382f9148617dc16784f9145e10a40a0898709fa217c0c384f5147a11fc363850720121a2406283f5075e155c6ce82288f930fd41d5476f8312134c3b78d348bef271c0a0898705f2290c23f86c7018a0fd47bd85f68c4f189c11347c78aa6151c2a6855514910be61e582cf08fe1b1c0a08987018a40cc1d542f385f212bc1794773885e10b4252470d8282))) (q (q (ReplayFast.packedGroup 6 0x25162d487470dde25142e74cff98320bac5a04cbf815e0f946114cbd87be0b72652c2490f7931f6400823b112519863309088982b12047f74c01872e050251ac50b0a0a34b22b2c0231ee60a9c2b2470381760a9c51a42e189c61c041708702896308e42584bb9885a16242bb490987ba0f543038b670d8e3a4237bc4fb1edd16ae1288606895716842d683971b660cec3c6820b08ce081c0548b0287ab0f7439d860707ba1cec5b385110b420f7439d8d7509560f5448444ab8e761cb41ee83c91d110f5639d83dd16ce0f5439d83dd0a221bdc48643d59ff60f541e283dd0e761cb42d5861d0c0e2d9c2a284ab0bda24322d5c3dd0e761bda1b1c5ab07de121c14785cd070e0d8a5a4c98f113a2c3c417405580aa01b2583c1d318012aee2ef9046953709743ad4a938ea608e43c14a91823a3b224cdc4910a710bce00c801d05e510f6273843c8fe316a42e847e584ae1f923f6c5cb04e50bce19182f28eaf266c69b443d8b0210f20aec08b02ba1d5c02747e582961f923f3cb53033a31f2030c06105b51f9617c8ded1cf91f5e214858503da1c2a3eac2c51b7d1f46652810701ea2f920a3c24b028d1f1612a8e608f8313bc55d41a78bb6069a3dec1ef160d1ebe0138a9a88770fb421d42d58bb60b52114c59f04511dbe127876e8e27167c389478787ba425a3b2c58320491d561e38d028cdf08dc3374159899e056215bc401056d1d3619d87c48c4316bc6d8459d8b3a18823a1c5a51bd51b762c286dc8dcb096c81c45f18b0617c236cc5df1f7512c66ed8d5503de3b3c25882208adf1b9469240cd819a01da230cc21178a03bc63943e781d22dda19cc0c51cee370a10ac339042a0f9c6a887f687cf0ce43e887550f49085619c87a50fa208543aa87f6842b0ce43f887a50fa2085401e800b007e01041f387e70636141c3a18e3b00da357c3eb84a908ea2a4436c43e7a02e085219cc46106720f9c288856f042a003c020828d0e9a37bc355873920c51d36188802b18320c443a183cd07ce144407781070c3a1ce439d86ab0c463bb4213838706be1d943a68b6105de33d23a6c03d00161d323b2cd350f5d1d0e0148742867315bc2308215007a002c3cd83eb0f0e1ce439d855d0c461d943d183390e9b38ec03643398f36003401f83391c7604f439f874d0262352c17782e916910ce6005800d001e1ef4191901706711ef6014802b182a2ee407784248ecb41843c3456f88c215bc3b2874d0b0638543c3c3eb19921da23b2c4610ade1d5601483cd06221d0e5dc802f1a260bf4682456f8e8615bc3f684610eaa003401f87650fca12445af87d50a811d960148f508e871d0c3aac56f0f451d0e2308a930e6e1bb46ef83e70b2a16dc10a802f005600fc3a187650afe1d541a08787070216cc3be821b0fb60964106906703da1704102844f197a106465f47878afe0e1c2e0820d0ef91d562db802f0052010420587af073a0e2467f47439abe0852230c2150f321ef4205834108c21f043e281410b2a3fa439a8ddb0e861d542b787ce8eab0e1c2ca8fe90e6e1bb42bd85c10eaa08343b6474386821f140a0802f00560e042b5876d03fa1e1c7eb8e050eaa1f3c2fe87428f8b00bc01583970b5a0e02230c3ff001e010421a828d1a6a0e1c1cb81410afa3a843e284610b2a3b9c7f44461805e00b4233846b08c21f0a69ac341005e00ac6f3855b07011ef61ff802f0052182a35bc0f501e22de210ac409042a1f443de87a507b60f1c35b4215881200bc01482151a6a182c68f83c70f2d34d610a8409005e00a430587988d6f00bc01486b69a63067c02744df89be138449d428584ee0a8c14244a7808a010c25349178a0e1c043558313122d34a63768ddf0b360834833820508ce409a3c6c5ad0b161e32681c3230e220f646b086cd20a1068e272818503a6068a667c23703de04c42c287cb0e511b5e0f6820d0dad32ae1919010991701247bb817d0b9d31e60518d7b1eee173a5afc4f309223dba596c02b00912cae26084d1036d2c966ed84b6960f160c11c902e95e3160c80f4ab589c23f8a36fc2491f0d1b5e2c28e6a8cab052c17c42e798f22d440d08caa85cb119c6f242e3879a3f4a0d3c23d09da10a409881a71a960b8c648872b16460b9438142e385c60bbc55a84be834f08f427686d70dbe1b6c6ff86550e52069c1738c9085cb0b940d343ef8a2e0fba365c23b0d952a3e0f68a8e8cc3198480f4adf8a0a096470b4adb8e721c046b54abb849a08ec6674ab7828a2c5a558c5ab090e1732555c20d03da07e254fc0231b712a7669f8a92872704c41c94a978a9e387254ac3231de12a4e1f384b495230bbc5af4a8f88523702544c4e10be50ea66e184bd0751111e062818709de08ec1ef8d85088e3752541c10301f62f8a4fccb9501fe2daa4a0cc291d362f721d1cedb0d850ade2d88ea6853b13bc595421587ee0ffc3cb4203856e0e8a02ec05d00f9054e2dd8214811b023453380dd15810236533899d050615c42af8a77011602340a9908d155d054e583808d15e20a74533899d050610b421785370406054c1338a8f15762afc63d8ab706be27e47918a3c84072c1c29b808d15e20a7453b808114ce01fc2b3842f0abe174c0a9820315122a0c54b8a9d15262a444a04a898ace157c2e98ab1085e2aec55f8c7b128316ec4a04a8382a6) (ReplayFast.packedGroup 6 0x124251800d1c8b07d45dc448f891e0122625cc4b01ce3072721c3231129008601180209c772ca45e94e379f2a004a718c047073938661588fb29c2f130c26a81b69c1f3a8c2944e0786460c4c4e04dff898e392a6f6c4c11fe10aee15d829e9bd716447614dd58646233a46ac931063624323b6c76d06361da21a3c34708620a32469c51f11aa11d44694dc191fa252c7f18888983f21d411c882e981b005c708828094b708e4525c23d104125664ac8a5b1495089e5748cab044e08dc4344021804e0082113cae9195607bc28481890a4a41cc1134ae98a3e0c8c7ee4ae38802033a009c013019d2b16115857694db26740d78a6d15c62ba44338ac4965f0aec5974be7808e086a21bcc0d183e10dc5f347dd853610c621887dc9b7f03f4613409181220acc5644db980d6012261bc05f002d21b64368c3697e72e8461b80fb17e521b662b80e717e51f463e88bb118ce03bc6054417882e21b233fc16b0cfd03d66368bbd01ea339a6b7cd6f02812a0e00880ce928325043e88a82888306b42204d7b812235ea540c029150136d665882ed196d36c6798806c9b3b30c45cb80fb17c9360e5de80ef183135ee0418bbc9adf11b47f24d6b85920e72161cba118ae03bc5f94279858609e410184830535352e5fc8c3901f62e925b9cc4716e631b25e8cd4b04e52dce0738c1890cb03bc5e8402180422dca0cec19d10c9021604780849ad330940778bc8810b02145cb467f856a19fa6afc4fb1a5f16246974d4b823a0122617c3df214530a609180349797136c1dc909496fb05ac7e04b5b8296205a108c211040e02ec2e04a83979e30a40778b7e9283250408080eb01fa2daa4a0c94101d2039c5b849f98fce2a0c07380ed16f11f9e3f38a8313f11f9e5be8bcb021230ba17fc2ff0fce2d941748b588fcf0bac1768cf885ff33d45b082ef1a250bee30582ff05f62eda329cb3d05fa2d6a173c2e70ca61f9a5cdc14b07f60a446a544f982962e6a110c23b030e13bc27c8220875b169c19b83cb07590ce61ef83c7059e0ce26adc42d09f6136a365c1870d95355e0c3823b1c3134f62ef8323059e14a437f8df91a7a34ea6a5c0750a2a187c1688677097a41e23f1c0290fc532562b1857506ad311604f82bf06552e0e028820d00112a0e0748a82968f15dc83f84da965302a46c980e701de2e0a484c1ef121121a61918868950302640244a7f88863b824dac2831dbe26743ee499988ce3b62484c1ed11e924066ab8d7491e30a3c2394173805a05cc02448e19ade35d2449c1871fed21b675f8d1490d7169c83b4869862620e2433c1a110cb10dc0e54859808a011c0f448518b5a41f2424ccab1d0a261221dc291087520ee47888ef0c1223d21bec5ad06f9105e20b84151a190df61be85cc84a3007400d8019168d024e049898b049224ca049c251012520a612a824f04b6240240bc5a1040920161f483e513691d161f58b2886f723841bd4685802600540ca437b86f61a1450845fb912607b447943ab859e0f1c1d543cf848e09ba0e5c859039621442fd88290e8a2cd21d0c3231ab5072e1e383a1048e072c43686b5079e21aa375c3d50d8e412a308c583047226622fdc3a1048e072c43688590bf6219c23887351bb61ad44358f4f100917ee0e5886d0bf621641d082470c221cd4622886b09622012308c1cb10da3d1c40b45fb90d207f440b447187d635d21d0c3a10d6a21aa1d0c3a1079a21621d0c817074220a40e5886d049a33ac35a886b10b2072c43683cf07a221421e7c3dd1d150e8642c83cf10d60f341e7886b039621b440b85a10e8a0e8442886111e020f5c4028a7f1a561c8c69986030a2220ea1d0c3cf10d611c40e5886d102e168440281ed14fe0e84424878d0bf6242454087371c9e377c24384ab10c917ee0e5825710d90f3e238858b039621b440b85a1188a353c43385fb09920f141e78e1310a2030c1ee82cf1cc63872308c817039621b412c83eb19d60ed46764471902e072c436886903fa20a442c847110a20f1c1ee861110d6163c1c18d4f10ce13241678fff1c261cd406190548c23205c0e5886d1a96383a238c859102e072c436886904b23d1c39a8ddb107634dc188886b19ce405c19442f98256136a0e5c83b1abe21940e58851102e052c12a807508e220a412e8c950c222ec20e5c8170296169428781cb07ae1004424883b015e0be41488a590dd6155c33c87c49abf205c0e586ef04ba20a40c481f11ad20a3c6b588510802357c41d8849028a01d40578fb3057a0a64009807d1f3535ae40b81f1031209540e583d70e661a243559037107535a640b882903e2062428d85af1c12119400881451abe214406780c51076184403a8b869abf205c12a81cb080220ec424851500ea0b42238c14b0a1e09540c481f108e21cca308c07d00f600440a7c043029d025e226814b1c8a2e7402c807b186a025c0598f1c8397205c6b288650a1e052c6af88690b523954308824704ba20ec267882900ea06240f881cb05a219644248d550d7a1ccc0618fd910a1357e6b288650296143c6b48efd1dca1cc44148849048e06240f88d5e9ad33594432886708da114c71e871d20ce20126afc2d100ea20ea6a5c57b164a1cd26a3c169072134fe2bb83570506267269ac18d1ad134b6106859b0b8134160a7817102e6173a681cd7f1b65)) (q (ReplayFast.packedGroup 6 0x30c45b1854314f2336463080bf044216446f38d630516035c05a8cd319062c4460186b90e0508866bc85431f2a09ec11081408a871d144fb83fb139509ee26784c7185609ec78b8f0e844329e43138a790442150a5b1cd7903c2035c6ff45fb96c617ea313c6271315088612982208453283c11489f4990b233c1e588ba94f332e4642823d14f132e646788950476200a642c861046e2622110c595044132060b58eb680ab14d40f080548f9f0f343e74c798ad20d5a38cc1e109ee1c640da8f59031604fa638c0430655312e27b80d7036a063c0674c49825615da56dcadb1ae92f4e5958bd2988720b411e889a96c3096c5b0467f818219fa61bc8591a3930c6205840e985f15ec7404c2d8b2a3b442df457d8afa16fa3f0cedf1e2e14f2111c1ef04451e7e5958a40882b1e7c3f0440f881e1052615c58b1bcd307676485cc97eb062c00b441598e6346420a8d1e877b102c1de479f8f3e31bc20c8c6c881f103c5fa4055813e01525facc750836346a208c7110d8e0f52207c40f082231ba0f1c1e313112e565ca810717c52f8626384cf0a7d2f5e519898103fa24aa0f1c1e3148d24b6520898503fa24b25e9c31113b529c64ce82ef05d229c25c9ca3f0796282a5c8c5191f3d2e366088c25089e2fb25c0cd071a42113c6504b779506004c61b4b6f818a283a313ca4711a2189c43145439312209c2a189548443181c39a8d551bb62dbc82f84b10442200a5b7d0231311189e2bd84ef03de061c3134b4f96f606fc5f64b11811e02245a742af933a0abc1518b1083c707f449841dd83ba078c02449b987be0fa44dc492392f21e244914b6383e207bc4404b61849e268258acb150fa52d760148b909293252416d4b5789c2387a4f9cb9313e630740778bc296570c8c59541bd9b9a06f40e08b9c8d331a645ab80fd02022dea5abcb87020e2f5a34ccbb1181603ec62143038d320a4a17cc2f90606422a583c57b1bc927e65b78b8c900b030c4fc44418a661102387c3eb10091bde2728b068933126437b46218a2a18822d9c2c518f10b4612a82d087530f7c1d445038a061c3a14bc5b3052d2cae18989ca958b31545f680ef1739088e129822293e703cc07b8b76868f0d1c67349019f9a0fac61742239202088a4e3c5890932173a4bfcd151d7232e23f3c7e7128b343c5b182eb19ed1f9e3f38b5705d22d723f3c2ed05de33ca0fac1391bd504ae79981f5025606c237bc1390ded19be4b983cb1311182e6f1852886a70d4c62580ed01e62f4a1a9cc2d17c203fc63840cd819a30c45f280ff18e9033606680e701da308a02fc05f016a0d4c30580530981182e06e835289ff3cd417f44c181ae0652251c35105fd112e06f80d903290ee606b8b8a86a70d3c28f83511b250c0e07b80f316f50bee17d83030c150be65f28c7502122e5a113cc191a2a04245de41958fce27e4066cbd701e6313a036c94900f9017e03680d706a2017c79a806d01b20bfa02fc06d01ae01b402c851f128a179403685a90946089c27f844b0c1e0d241a980d9080a0be41dc842f090a363402f84db019a04ac0ca44a381b2354217cc35100da112c20283b906920aec140866f044e0e6c28f84a3007e183c4a283530b5203642f284ff138e3c2c17c8576819b033456242278cde25142f285a906922ee4036844b0456119c1cd86510186147c06884c1039a3474271822710d1184e5fa8c62898301b406887ed0cdd112e33785cb128a0e6c1a4835306a216a42f2851f0dde184c26084cb0aee112c642826a889712646c8844a8cdf19bc2d483530b9e098403689450b520d4c2e785e506a20d24615866f01b2354428f84ff00da183c2d485e50a3e0ca4202901d0f1e1c7c83f8bca8cdf01b42d483530b9e17941a883491856082c4a2851f0c26132c2bb8329024a034480e826f039a19bc68b8cf519ae32044338b60928b01b428f8b2b0b9625143078b811892130c26a89f302de25fc50681b2989301b4595851f128a2e041cd834906a616a42f28577173606bc642848516252e6e0bc8eb2970301b41a4835306a216a42f28bb91c5a08ac79949459656172c1cd834906a616a42f286ef0c26130426884cb0aee2e044a28c851e352e061a983511c5a40747994b2b86920d4c1a885a90bca087c2e78b2b0c262e047918e1697030d241a98577024a09840d74b2b9eb2132c5958eb30aed2dd66b48c7696532d1463982ed18d929f60418089167929ee12a8b9a90d3360c636466f9956381c574866f10d1219603a89028c2b316c5f2820118a90e7653d8a7c868f148467742c196520b04074886485832e040738b7480db01b41e8840480db01b405a834680db01b41ce82c11e6a037417f406d816a01b41a3cbd901c901b62d4840500ee1c7c2c5839b1e7e367c16c851f067a185430785e504ca3a6408e82630b9e3124725849902f20d1c754806d0a3e364e19482fe8f771ee41e387ba8f9f0f1c42a47b98f9e0f2c3dc4c47977a311c07d8c18985730ac5dc4c8b813a322a615cd5f1eea05dc6c841bb837630c45f280fd18cd06ee0dd8c4301e22f5a0ddc0eb03752f7e020839c97b3014c5c546158c2618542678f3e971736745c58b8701de2f5a5c5c0e901ce2dea5b6cb8b01d2039c5b64b8b971603ec5ec4b918132322a594cbdf172203ec61543e79c762ca41f38d929c97) (ReplayFast.packedGroup 6 0x58e031842d085e15cc24f408b8116058c07185371d560e720b1c0df0986157c6a7808b1d56022c52180e3073a018c265842d085e2a8c24f8f191f42038c53c82ac8117037c1a7827301c603642b8817b15de2c2c04584d5098606d44ce801d085a3c8c56582ab14da058c0ce8a670652147c0ec86690cc602fc5728aa51a6229ca0bdc17b098613540da842d1e4629b41568a670986132c29e8f190f1e21722b9c87314bd0aae26a84c303622674141842d055515c6031842f085a127c64784cb0986297c29f417b80c6132c21684c3085e14fc24f878f15e600220b7c7b9079a1eea031c06302f600f4370816e8acf07c41248581053b08ec14e41b385d22c82031c17b0ace157c2b885b30366018c2b8817b0142159c2af85cf130e238a2b8ca610367018c0bd80a103660b146bf41b380c605ec0508f431c8105ee0bd806301ba29d20bdc0df00c505be2af8063133a0a0c2b8908c80c706cc2b3855f02f6173c29b816f00c60d3c1cb8b3313fe00bc4ce842f0f4e1f0c3cc829105d22c220b7c1b30ace157c0bd85cf00c60b24641816e82f706cc03185670abe172c0bd8f230ae6028c59b85b3061a1fb64ce8283085a10bc5758b148ae7018c2e585730fda2b0426584c30a722ce45908b33083a3c4a3f6c0630ace157c0d985cb07363c8c645839c8ae7018c2e58f2301c60e7670b899d085a2c0459c8a7710ce2b320d9c0630ace132c261855f0fda14ec2e78f23073a0b1475e81b2873b29ac26a84c30ace157c3f685cf1e4606c46a7857314de01dc6fe8aaf16660e743e78aa115512abe4ce8a7915f60ba457b4a6f9e46035c0d94a6b8ace157c3f685cf1e46038c0d94a678336067c53547ed8fda018a4ffcac1073b107459041b389aa130c0d9899d050610b44ff406394c22be40318a6f01c90aae5548acf1542072a031c2ab01c6159c2af85cd00c600ac1ce40639e86026c03142ab8ada105c06c899d14de2ae45378f231c2e130c2af8d4f09aa15cc6fe8f190556267400e8a67166e29e45698ab3158e00940ad8ac894df15b40718416833b26742168a6f158e067457e4a69808200f4195408b94ce2abc0458a6894eb29c453a439d80520e72585cb0b13392be62b680d9082d2ae655c82eb14d12ace55980bf15f10ab64ce8af705d629ba155c99d05560ab458c4a75933a2c6c1758a748f53113c3d44cad856a3dc24ffcaeb13fe072a647c4cb0986323c29d4773808200fc3b94c8f90e614fa5d3c519174d2636296898c990f02e405e8be498bb095412788f498b314646474c3b84aa01425edc5e71b29136e6f681af1bfe374c09f405d80ba136a078cc3b01e236fc5ed4ba397463162078c0f101d62f3261dcc5d17f6039c61d4ba78a823b0429f4b0b85460ab45854419883233a25d0c4051ec210223eece3104351ac628c84088ba7165477185c08ac329f40408b44838f074c42941c38a26071a0dec1bd195a321c0e18ba086ef2f84806904486eb0ddc1ba87dc894f0e041018356874b16b41cb85d2871f106c1d24327871e1ac4193445b86760e021bfc55b0ac20dfa0b9c17308b6129a246c48d174d123e1cc8048891b12342474cd18282234444181fd11292f4e0928dfc8a3b115c28e479f97a61e7a3eec2bd0fb92ffe5ff8fdc980733641af8c0297ff2ba473348dd91ba002246ac8d5128d0e861f183a1211126be1888323135d2c162d48bf0933715fc696436189e6266a1adc35b06c22ffa385c4970516357a371c42b0a1e2aea285c14b04ae142c21581ed0b3e2c1438586e30ce60d841044cb98af6160c45a4ca98b4e2a3a2e9c58b0ba5323e279853e990b15ec80f4b058a26095c0f68b05202502b627780ac834b13940e981850349319642081fd102125664ac8fa498c3222c0fe88e89897426c4ee489991321c8a5fec1450b5e05621aeccd319a20d745fe4c278906309c2394c41859a138c6f9469b8d363e9a030c27d00c130f60f68d28897715ac2e843af89760eba48bc4e3122d12ee2f084ba882f159c20b4c3183e2220a613cd631abd2ebe2c18581118d2ea60948d0496f3131c2678538945b15ac2e7450d8cba377c2864633828235bc5164347868e32b21e0cc2701fe2f6a0a4c1492079020653e8081172d05ce15e817287630ec41e044178abe15cc2b88d3e82ef05dc09d4413882618ca080c101173603f45bc4413882e104a319c41718dd125604581670c65124e24a8493009104060808b9a8c67067c3198d3097372ebc62080fb18112e4e6f68f3b0e311066673841919d52dbe6548ba9037e323a5b1c1af09f62e6a209cc75082631b202ac52f00a92c4667680f11845088635a840b0442039405a8053032923260c690988e07229445887e511911ae611e88628c4f0f2c4274229975e30240778c648443088405a80c700fa102c17c42259b360be2110cc310a8608842058225187a318405a80e718050896110840b044a02d41a942259862102c1108f370cde321411c8b6f0d71088e6018c3d01ce3182110cc3104460884205837b14f23374546866f190a07bc66e866f0186094c1128228844708841bd80c3081630c4313870319ba2e4c546866f04463212381c37b0186347c35cca8d0cde32140f78253047208a2313c1e118950886110840b18620ca42a18ce11a2a09ee4248fdd04723f82110c0c30816))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c3b984611b6602d2009c26104ba004c09481490392178c1168db3036d08b6416889b1f92256a0dbc5a9036d072635a825d025205244cf898910b2178c68e8f5112bd0526009820904c216a40a441b780be23e20accf0d0829052613a88f905922c4a094c20900260984093c5a910cd004e130825d04ca052400981e10252060c09381590b5e14642328d650bc63f6c1bc858e824f16bc6b285e30bca051481e8127002a00440db8fdb15c62e2c1bc8f4d05b615ca0dbcd650b5e14642f181e1016a17ac20281b70392084400f83b50a6614d420a8b2f1e99072644a8a79041a2e8a0dbc82f12da257444e81850a2a01d40f682d082b316bc28c85e51f6611940ac848905321a142b94173871215ec6ae41298bc611346c48265029602cc5624013829209740948183002607340b985e3036e0fa47124173930a05cc0a041b792ba256c0b9c4e10459004e12e81290306362413282610c1e05cc42c862d036e1b9c2f180b304222dd47908ac50026113c100829b182106de12e8265025236240db417384ca09741308209048e04a46c4860f065205cc0dbc5e3036d06e60a58c34836f060c05a843282e7060c2f286e70bc610cc2f18183039a19441bc81b7093e13ec2b28172836f2cec0b9856509f621240e48d170b7633120b9c14b19b504a6132825d1aca178c0948fc71e9606dc15c8d1c8253099412e82610292146c6b285e302e621647b38129037240f409380b31716007c54141b98b5e146c6b285eb08ca3d2c59786131e422b1430a886914f2080420f8c1a82530ac42d7851b1aca17ac21f8441025211947a58452825316bc6b285e5207a04a426580b317160edc541417382fa099412e85e302e606e405981b7909221a20b9c26504ba098428d8d650bc609dc0db8173070602cc229c6131e422b14434820117d207dc3b34383857a17940d4854f1b3e157c1bc884905810a561b6805e836f09942d7851b0bc63824232818b02da06dc05983b884ef0b1c68e422d8d36114a0e4c98f0012257403a81c8829302cc12e82650706060c0a489a3045a178c0048141064621a468e82c705723f1a0a4c26504ba09841c181830cb61d646c0851b0fb61b9c0a48a8310920ca413b41499c12052414a8e188fb735943be8849065209dc1da86808efb10146b247679c86226a3acc5e3113e0834790465b84ca09741c181830bc608b432d858f8b1e2e2a32dcfdb12de42844af458f83ca079c5418e090292363c7d94383889a362413285e30865082612e8265005600a401684850412060c219876684130984132824710e6082435a877d04721d2a104c485041208e40168029005610cc3ac4209841200f401f87db0b1e0e0c73f81e8841306240f885a50296143c42f865b0cb2377c6aa82090c5e00b4014900701f62e22439c02b04ca00a430948679a86320a412c86718fa08f411c882490cf25f442a8237118502b62ed80ac90bf09b4139824715e9217618486ab1b9d1fb61fd8146890707ac26585e9121230c444a44738b1216b4241847306da17323e9c5e11b791eee0f08fa104e63c4438c44f980ea095427c47b984b23dfc37d45a381662e2a1d4c3c907510176332805c87cf039402980b307cd15c62d6858b0676132a116d0171aca08b420243d38312168c0a583d2845b405c11685b1067615c23d4c46b0db915c628c85e50b1e13d42658431129215c23d3c2670fa105e60ee84f7031a3e4c0da81791b711e3e0c78bf48b7b15ec2de47738bf209ca112c22501991c7e6768c6701e6302a29cc4f3092614e2365c3f71cb10dfe46480db06fd198e55d872a8c53166c81a44bb8b4e12ea2e4cc651041170636185a91db516fe0c48e6f0aaa2aea1aec90b0296274a1adc35d06b6300a2d9c85f1bf915de7e886fc803f007c5ed4573803e26322b8c01f168d017600f805c8adb007c6244055803e01522b2c01f16ed157e00f8bca8a9f007c820453d803e27ea29bc01f0e3d135600f8d988997007c2bb44c98a0a3ffc6dd44c38312356225dc42b1cbe1f12234c0750312051a219c14b158910be0b08390885b1324268853884f309e41c0441784b23be2045c55701150f062df8d470b810ec644c8c90873b07b453d437fa03207840c68bd304e50df61fb817a86070fdc5ab42af862626fa156c5c90f910aae234893a84ef178c16042118bc62e2a076c3c101da03cc5e641d9921a22ac10689dc8367158c25d4101818604020cec3b11c190206032808080c70e64031417b8796369470e8545059e153c7ea83a682df166c108416389c634f20aec01902b9023605d85648117168c52c407789de1b2a031c37f06f9007e00f817b133a03741778a76803f022c031899d050610b4217843302c600fc016802f0ee6007c55e8c7b157e1f0c3e98a3d027a3ca41e687da803f007c0b1803d008201dc1958a7080ef022c0b1801f007a00fc0208db101ae3ca403b816e803f058c031819d003e0d645ef401f80c61dcc01782af00560234016801f0116267400e8a9915ba2c3459880b702c209dc22783030c51067667e80630ee600bc016802b011610bc5988add161a28dc3d4416382c606cc0ce817b03b2130c265853b058a320a0ecc2c5133a0bbc75e8a7682c7058c0d9c17b036626720cec56d0116105a0bdcb330117022c0318773005e00b42168d970fd9) (q (ReplayFast.packedGroup 6 0x31e2019cbab00662e5c04680d301022e9401582630d3102360198b97167a037c5e2808d05de2eca046c02b16f600cc5cb80d1170e2cf40408ba5005e2edc0168b9d098a02341a88bc10176099c13b819f02b900ce0538b9901fa2cf453e80191b2e10d401f800d0276065c0158b7b016e00bc5db802d173a13140198bb308860d541a88bc9178a2f040b0835f071d00ce0178bb7011a006426282850d2a1a5c315863500662e1c17781c981b22f12053c0a701fb00ac5bd80d705c9029e0538bb3005a2e740ad801b00562dec05b802f176e131453e8355011a0d445e28bc106be106c1c840a7805a2e740ad801b00562dec05b802f176e131415180a7167a29f40d0862b05de2b945e28f2701b22e1a053c02b022a0ee2046c2a3054e2ecc1a88bc081030b0c105800d007e3c245cc813b010206ac06e827281032cf400c802d0056049c5ce815f005e2edc5bd80a7069e037c06c8bc1010202345c340a7967a0724016802b024e2dec05c8319172e03445d58b87014e02c431d8ae51a6203f413b826517610c6601f800d1e122e6409d802b041604543e8827303c2004c01e804106660852172c0e7170d07260158b7b005e2edc1af8bc1058607241a882e51e122e62172c35900562dec0178bb706be2f0479a8041007a365c1388330839300ac5bd802f176e0d7c5e08351069e0722161c02d0056049c3a542b182be080454f427781660ac45f98cc104ee315c06e8b5101be36d2158c27701a2315a155c4571d750a7605f904e84ef0454059886d05863dac658829d196e09dc1768b50853b02cc08a80d910d909de059811500a60b0a108c2bf1ec907265e28bb305d22ef20c0cc171986080464c4127973a08045bd40918af60a72009c127002608241308265048e02442d48db30b16350c43380b50fe22d74589805f0d6a07340c084051aca361c40289f90a02072411d82768303073415582110186072411d81808393072441f42ab839a27640e480c3042109de0e486bd13aa1a240a590a6839306247d886bc81231ad40e48091024e004c12381cd04ee06240f88e6f0d12197426989c9053707c473782958d161b1c8354277937a0624269865f19f6285c507422d840e16e41b241c99ae2004c0938091039210041328247031207c40e680b30422030c31786890d0e19746ef84d313662774455820f815e18a20e4c5e3039106de1e88f52830337a40db840119c102460c080910026098413283d10a3e083c05982390bc60ca45ff8868841f3d4c10782110ee606da107cf530169060605982650302178c17c41818122049c009825d04ca10042f181810c2608e445990a1114d06061eb81e11716030c30985eb047208ec3fe84690ffd0246093801304c209941238181045a08e411d8277047206240e685e3117e142427087511182228c3a7857b00ea134c5d28b970cb2189405e820f1bb61c1c80f8e690a521074048427783c22002116c2650bc602cc30941818302004c06285eb024e07c4104825d0bca091c1168519028215ec13b81e114f109de2c68c3f09ba1592116c1810026031409381f1039a091c0c4862f0d121afc32e87010e5e134c11684e10a123724292814508ce3ecc1ae857b096d08b612380130312073409381f1018a18bc344865d09a627120acc3df079205620c0c013048e0f7c1e4812702b307c40c488d70a920f7c1e480c5132e18bc391868b0bda1b1c2578dc2824f004c123812702b208b413b829503c20a6c1e483df0302206c4cb87231a6d0a6e40984ef1fc6220214ac051052a2ad4440429587920f7c55a89970e46407c2bd888884ef05640938013039a0a540f0891f102a08ec13b4295824e004c123805109c23e1c44142778ede240a116c5a902b2049c009826104ca091c13b822d00a2101437a422d8b52017c116427784c236ca0acc5e302b2072613280b305f1056609385eb0026098412e8265048e183420085e302b20144270805f045a09dc6e08ab510fe072418c4277956a220a116c1cd0ba217542bc84671e1a08b4481904d110508b620a83c50a1237920e4c07510f905660f085e3024e004c0ac881510ca08ec5d541598026049c2f181e104ca10040ac8811047606de05a861282b3004c1eb81cd048e06240e441278026091c0938159202e3f6c0e68189036e0f5c498890d0393145403a84d30cbe33ec6f741b7923614646c38d651296250c498838907ca243403a82910bc62efc15d8bb482b3049c8298013024e078440e8927039a222c11b876f1219049e0098261039a091c02881270d6a062428485a9121a01d4269865f0c4a33ec383893111aa0fa418484af0a4e119c2e786210b120aac4a14127824e052635a8930824f0144009824709c60734093805102923604482851500ea0c6c707414980a2243446a81890a12134c6f08528824f01440e686b51296062428484750a4a1bf432b8ee880270824130825d04ca091c009812702531ad447f41278252052409388fc829304a40f0880f09de061447a81cd0af60f342f6872b0cba134c477412991ea073447d8509025223f40a483cd160e331c233846d0b76060c68c8d65052a3f1a0a4c57b09c214240e683c50bda1cac3808f98825323ec28481cd0b5204a41e281491b66017a0a4c5d10baa15e4172412991ea04a44798f5300be05642ea41298792) (ReplayFast.packedGroup 6 0x15046608403112a23d44b2839d12a9100e1e683d115cd0dd6233883b063a3b2c37480af19f6259450b8950863b119c243831c813f1464063809e85d316a437a8a9b065e0dd204fcb911da610b404f82e887cf031469140c7818e004c3ad41e584be09aa063c1e703ca031c1f384030ba915d62b18a2c8acb032c2b24573848e09aa2b2c40b0519157e2b18ba882bb092c0ae453584c21e9a1e9c25507a50a2e2c8828a8a5f15fc555426d8a323bea135c26d04d5142e2ee850a885b07845c94127824e2e92201c39b0091031e0f38087093614bc2168b7904c2100c7178d4d1c26158c2b5857506c21d7406380168807079c043839b0abe099429781e10d6a08841e88403082629e4269452f84c2157c19781e504ca0bec29a852f0a7a088405a80d91281157e0f38db3010e126c3c6455381961022136c26504d90a162a985eb050a08f411c880e8aab205411e88828aa7207447f8237111514e612788fe84cb02cc13280d10bc61a62142c28510f50a2e145836f1fdd14ce03a88ac8a4b2fa40d08b4089eb096c12a894c8893169c6db4437889210dc0e544d389a6149427a8cd70166301407d8cc11755149e06e84a289eb134c06f8cdf09ea0bb45a9452581a230fa27ac0dd09a702cc6028c6309a602cc06c8cdf01ae2d4c3098f6b05da335a269c0e7187d12be5cd84a7894e040c07f8b70894f2dfc0848bce893b095412d89328927121c3c6448f8a0a3fe21fdca550cce2b5a045ca7b015e0fec148808a86d70dac22c845a891b2d0459e80ef1689121612782d307ea031471385530a8e15342aa8e0a88db0fc4747446986462342199c193018e384a13ac33304ea23fa199c99f1efa16a42f2840106e909d64cf85a90e8e091c4b780af0b4e257c4c48a1707021aa413a8ddf04160ccc1034457a10e25ca229c6b512dd05862c1857b02c10e0623384870c12060a1bac58b080a0cec1cb878d156202cc1ba83808883234c118443f84a611c20bfc17f165910e677d82c71f4110ce5de8e9d016a01645b9407784a601da20cc57f0b2a161a1f3c1e705610bbe21484e714a1002e00582ee87bb002c59a43b980161e3a1dbc00b0a7105e60058178874f002c6814391801612321c1c00b091d0dbe0058492833b002c0ce436180163072110c00b0441077600581dc8687002c606432780162f4217ec00b15210bee00587d485d3002c7a142b180163b22152c00b0f150a36005877e8493002c7cb4233801635da10ac00b093908260058df48373002c1a1415980162c4a09ec00b190502e60058232816f002c70840178016005a024c00b0091021e0058d7e8067306c5f2841f183100be0838bd4805b03cc5c7402b8a0a182a014c24902b1003605c82b0801729a400580290056085400682f914922e2a006c00b01be0852005c00d005a00a424283b900161e7404387690066052c0848ca0801700bc242802d001600a43ce8033010e03ec3b480af0f2a2b8c0dc40878ed212143ce802d0056052c5f6402f816e097401784850052021c3e1879d00ea0c6c5d6408784ba021c017802d196502de12e8087005e12140168cb30fb1021e12e8775005e00a43b480750eda2eb2017c02904aa0edc3b4400d816e003412a8768801b0034673802f19ca0a940148033010e00ac60580b70a3e04f4671835106aa33a420c835f01760c9a09ec2e905d633ac0718b54816f00340178029005600cc05b8107211e304205bcce705fa3392020c4290fa500fe1e68566807b0614371400d801a00bc01483d705f61e641f287951dca1e941c183dd0f2d00361c880b70412146400687a309ea003a006c391016e0824242803f00820e9c1c880b7041200345c8826506dd003e009853e801b0e4405b82090a320d8401e8041007e36c4007828d001a04f41c880b704120f9c21990530e9110ce00987de87cf00a4019802f05fa194c1758cf08413414c3fb40b7872210cc1f38247016e10e40148033041206fc13b40b78a320d842d4879b09ce16047018fa10ed21e0439f81f1016d10e60148033005e00b464b82fd19350f9e1c883e708670ee43d243e7807e010424283a780262e9a1b7c029005e0dbc019802b10d203bc17e8c108723414c1d38391077300a41dbc07500650e4630082470f423a5439a8ddb0f461e842bd83911a490e9e123802f005a00a41f783b705f6341c6508d15074e1e7422787390e6a2e042ae8ddb09221e6c82987a31a22160427382e908710ede300874d08150e9e378861d0f390e461e28214871f094c848438387a208521bccca70be50d962838fbc86bb0f6c63f433383da227a05bc23b016d0c663978f4e85df034411042e58a0e0b34189830885870ffc288807510b90aee1e68d2b0e561c8c39686ab1a66188c70d42a385763aec2e642858ff208ec4454231846205842c988e882c305040b08009050a23041e8832905c505860a0828511820a8c47590630e721aac0b042a38bce08c428c86e7111222d405788a900ba01d47cd428582820a1444e824f02b22222142c75f050a2cd4460428582820a14475825d0dde38bc44488df02ae25da142cdd1050a1e1c47442858462164a133c3dd0d8a1ce454b83a682c3285c454415d818a41ac346889282770cec25340fd872e017a05bcb1d0bdd029e2338b02811b3e8477d82c7201a04743dd40818ab6))) (q (q (ReplayFast.packedGroup 6 0x199e35a8a008cbf1ad44a3465b8d6a293a32cc6b513b1195635a89e08ca71ad453146518d6a21e2321c6b5133d18ee35a89bc8c671ad4514462f8d6a2882316c6b514ad18ae35a888a8c431ad447646198d6a22da309c6b51185183e35a880a8c171ad442a45eb8d6a21322e7c6b5108516e635a88608b271ad4418458f8d6a21c22c6c6b51429161e35a89ce85b31ad44c8419d8322067416b82d9002d09ee35a827a868b179c1a284308aef014c2f18dec8a870fa41f5890e8207313468f8103178902b61698c910e561c8c38680ac8a5f36ac1d342e1902a150c29788110d6a150c40e875705c1150e2a187351bb61ad440e8d2b0b061fe22a1d063103d14be40c86b51022207429788130ff22ad4855880e8a5f1ad440e8e4d0ff1137e35a894f0caa29720e1cda90385136e38886c5007b13c401e8182804f009c0118368886f0f941ef89e687671c3c2a142098466381406583b30411028682180a114bd09d613580c704320fbc243826f0a8209d421b42e1802a206a0ddc7d100b206ea0d2c18516460b840d244af872e02cc09d44a78262161411b81ef119908ae271822a829f146c0a7449f82621f2a192c5df0649119628285770a45117e376866d20ce3e8c29744498ed639b2220c441162231d2220c10b01f22f9221bc0a100910c960f8824b0649100e25886730c510c9619b900308da0cdc80041018a120c92017c101095e00bc5c2439d8b9635aa001c0031d610e4606a8e368703092c107437780ea256a1a4c3491ae9018e031808686930c2c0a0432d86ee0f0a0b9c173080624ea0b9c92b06920cb44908173122a0e747ed8936865b0cb447b80c5072224f449583c9088e072c1ce89372036241418789690f910cb6196838112790cb60b98915073a0cb449b41738d6a24ec495817306930d2449e4173873a24dc00a89390d6a24ec4958173120910b611d84d288070e748298936873b24ac1ce893d0d6a24ec26f88850b063f8c4828caf11ee42ac490439d8d6a0e0449d43919bf624121c0c92b06930d242c1888486930aec482432d8b62380a158c2b10a8100761a487530036007407180d709a61a0419687cd19f22eec549823d0f7e3b1c3a08355851201a400b4349803200745ac835516ca0cb626986810f9a2a4c11983cb0f6908ae16783c706463f141334105894e042c086810516d1060671784da821f3e445f340e581ba011e196834f075206bc7778da1065a011c1c08d350bd2043c07280b30692162c1cb835106f60604152825b00b208a411584cb0b8e09ca0c0cc9f196a06fc5e18f6b1289043e0c681af1dde0e741968da11fce37b4087811d1419043e6f681af1dde36841968047075204741c8818d1fce238c0598115070215d46fe80c3120225fc02881810f3e28d40878397135e27c21d4c0cb05190cb60c68eef035e0ea4092832d031a3bbc0d783a9024a37f402383810166214406c8220875309cc023818d036603446fe439d824a0cb61318d4c808f0634023856b065a37f207fc0ff11890e564618927041a289207fc929041a289a023c18d1fce3bbc0d78ded1b42265424f804701660cb46908c2501fe3142196c39d1305011e0c68fe71bda3bbc0d780471b422652023c18d1fce3bbc1ca83811a6a06347f381af1dde0e744ac8da104e60344763813f008e037c319832d05c601445c18c8910dd0e767ac821a870337b412e8380872b110446e43818c32388a1bac5f908c10a965468a1f145d0a8e09e80c705460a94205801305d32f9c13542a583ce0a8c05a826504490a8e1ca813c853336143918d61075109d615c849b0a81053e2328f4508bd050e15f8080813f08e4269408d87d635f200ac01505fa00543ad8263018e150479785d4807f162c05a82a31821005600a814305d23f6c0a7809f007e26ac4e183d3120500fe0a7809f002a050c1748fdb0a320a9401f808d04e900fe0a7801502860a9435a8299139a241c01f89d48533050c0a7809f05d23f6c15286b50a1e0a641e989b3007e26b218ec3cd0da50a660a18187029e0a9435a890d120a069c43e4275906a20441e9883c813f050c54d80c70d6a09cc04f87fd047208dc421414f82862a6c06386b504ea10a427484d304e6027c16f8a78802b0ba47ed8519018e121c7df8b170a820ae414c832b002a053a13ac14305d23f6c3ad8247054a031c35a8275063a0dd427681cb09ee2bb41c083cd0f8e0b7e16685e10312285c28a82de870324ac4f683d314550dd613a81430bc20ba47ed875b048e0a940c384f106ea24ac4f68e5d015e112455b8a2a86eb050c35a82a504ea0c743ad8247079a1f1c16ac2cd142e145416a86a6863b24ec518905b0f1109d60a182a5018e1ad4139809f039608ec11b88d882872a6c1748fdb0b521bd41eb875b048e146415280c70d6a147c13a814309da23dc4c0896712ae0f340578a1700ea0e0435486a70d5e15047698edb0d3e376c3218cc1039635b42fa8113016a067c5b6414395361ad428f827505d23f6c3ad8247054a031c21484e7073a09cc04f80b502860a1453c83cd063a15041878375059a285c28a86a70d3e0b547ae88230506162c1e880af086d0dd6525888e863b0a14243831d03061ba41ba8cfb03da285c3fe439d95361ad428f827505d23f6c2d4875b048e031c29b80b503d6157c58b818306ea) (ReplayFast.packedGroup 6 0x4c12f8265006a314c26981a1168a17d40fb8013039a014c5cb80e3046614cc2698c5303ee06640d08b4501c631cc1e5804a80ab02cc643404b91021ee445140358bea134c09a81f700aa02f4090826104ca02cc01a804b0bf2035c06c848d06ea06843078627079a046a01ac0b30bea134c0fb801304ca00d427a825f023e17e406b821d091a068411f864f0265012e13285a30026097c10e80550bea134c09a809900a601e4025863903422d0c07380b30a4901562f182650ac204846bd80831516015442c8ebc8003192c57281f70342000403341358bc604d45cc41db845e08c20eac7a1046104862fa826104ca065c0ed81e10c3208740ea84c50c8a195c05e8083024204d605980ef17d10486269801b03ee059411f868f0cfa19342668217026604d409082a10b6e11dc08f8435095240f4651465789a62e640fb823f0d1e19340998121023e40f45ce464589a6314c0fb823f0d1e19340998121023e40f462a463983ee08fc34786910c9a18dc09080671699189e26981f70c8a2b9432581330002048408f8067207a2d32099c1f702ca04ca30cc01304bd17d6130826501662fe462d8f2101ce17e461c45ab8da622c411e8846883f107c5cb41bb816606ec74e80d10d31016e02d807888a3143c228456d8c260f1c39f455598b631bc33f8c7682e305c413545518bd6208c11c87fe8997114c2f582370c310ea62aa814886f70f5c1d4837a8437101c1bd897e82e305c405c41bd81a6014c34c417184ca098c08e821b02e23a740de421b8706086a258c7a7096216e21deca170d3a35b2005c3d100160ef21abc58b06ae132c0718b630ad9153683487390b5513d601a8ec704bd1106220871e89cb144477644b18f4e189a23ec3cb079a22ea143c497050e34ba1aec3c91bf2376c83d835c883f2f0420f8bbc886f17640fe828486cb258484f8954869302cc4f942bb878a088214acccf0be908ae54a8d2a83af12c439a82390aa238ac6a941d58bc6014c0d741c7852a1cca08bc117078a08cc0d1c14103270f341e38750822f071c0e681a303261a6c28481d503ae09540a084e30f2a1e5c10e8323022e1d446b380cb051a09741eb869709a62b6c24088e104860a7434741178646138c10e83df022e09746a280c306161b146b086a10d9a41c42128065022a0604134411787be0c8c3ca869709a61204470822b0486045c79586908327071c1188af10e561aac3918d33057635840c9825d028235140618a1713760c2e16786388327071c27a823115e21cac35587231a660aec39686231ac21c04350850903aa075c270814106920c2c1798323144e1fbc2918425084224d415a81928577359c0a0824704ba11c450b89de838f068c15d81c70ed205044048e4d10810aee0d1876907ba20bc55a8808845f08f411b875c834b177428481d309ca17f42c1872b1b8e15340d241a3834608c428481d30ece176c2fe823d0e562bfc0d241a383a6050427283650dfe1bf46ed8657046217f474682550d35056e0e98276817702ec4b6875f013e08c205dc1410ebe32e415d8a0504ba02ec4258d451ace030c4f384371a5636b41d540bb8ebe0aec502822f1c0608c448c800900be09743d687ab016a17f439587010cba2c8c11e84e1030a095428481d30e123e2c0d186f715aa3edc6668bfb0a52056c03880bb08f90aee0a0875f19720aea240c3eb1d3d0aee15d89b0852f120414b461784ca09da21dc18306ee256c21d896a8b67034c6f641819eb206021d1c9350746332a2bac66700a21964045862c845f16c42b5825d045e032c20286168a4f40146c4904483eb0474145836f03ea012227fc06b2131137e0638f3a852f145c27985911fde42040b68fab2075022e0a5850f0115064e08b86ba8323064470984d103260a5a198c9b914160fd44e240b9823a02e207dcc4f184603ec5e340b9866202e4135839b010d0cc605c87dd04d502e61a8826301ba037c06884ff01723a641bd840709be149c1cd83310fcd149e13282fd0aea16ca223c3c9088d13fe12f80df01ba0d4427f80df002a238c29347c788163e3226fc40706f6037c06e83511e6a1f9a084c68909be1952016c10900591f0e0f69014801f146400742238c8607c432f40ed81da088a35ac6b5112d0e5635a8394891f1ad424745398d6a14e2142c6b505091efe35a88248f771ad462541d98d6a0762264c6b509910f8635a83e08f6b1ad463041e38d6a078a3d3c6b50f9d1e9635a8fe08f471ad453c466f8d6a19ba152c6b505491e8635a8c1e8f3f1ad46ea479d8d6a1ff22ecc6b50bb11e6e35a905680af1ad402b446f8d6a11ba2ebc6b50bad111635a84448f331ad470047978d6a1fa23cac6b50fd51d8635a87608ec71ad43b1478f8d6a28c23c5c6b50fe91e1e35a8a528f031ad43f9477b8d6a1dea3bfc6b512851dd635a89268ee71ad448d476f8d6a257a3b6c6b513651dae35a88aa8ed31ad443a47678d6a27723afc6b514051d7635a89a28eb71ad451f47598d6a283a3a9c6b5113d1d4635a8a248e9b1ad44be474b8d6a27a23a4c6b514351d0635a88e48e7f1ad4467470d8d6a28e2383c6b5148d1ba635a890c8dcf1ad44a746e38d6a2622369c6b513e91a6e35a894a8d2f1ad453246958d6a2722346c6b513a91a2e35a89fc8d131ad450346858d6a269a340c6b514b9)) (q (ReplayFast.packedGroup 6 0x395c02a80230b06239a030c003073e0cc202ac05100060fdc72c80228007000c030898500aa27c402880630012008c12580af0806232a030c023079a0184194805500a20f4405a9093135e344a031c0630007000c030406380c601540118067013e22ca031c06300a201842d4805512d6256c2c5853701160d142af814f0305019e03181bb000209dc02880610b5201540578537016a157c0368b4e80c7018403180ab13420144664873b0c8201544b580af16c21f1c06183770225018e028806100aa1f1c06186bd0046018c27686bf0e5e3b3c473406380a207c45b0806100aa1f1c06183b3062e1b02030ca0b00aa279402880b5080a32fa02ac05500c2018c01f8a2280c701840288023117e160c2b783cd141501560308055004639444bc405580c2282c02a87231ae6248a030c3dd00a20d0403085ad0b160e5c2e683d1185602cc13c4061836e00244968023065201840fe8a9d12b501860118beb13b501565268022806f16b42c4826b0ba2271c0008036809b06ec12e80010b5202cc7a9834108023f7c15b8d65070a0164568839101b609cc19480a500c5012e12981d68037006c139403f84ba06ea01cc20b11f100d662182390476201a011c0350c5e008c321875b20d600d431786c90d7e008c32180c50d7a197a011c023007e097432f8e2f0cb200e4709819102ae199427c862c807319643ad8039006a18bc06183ab20de1b1201fc6530eb600d4317803f07aa33ec50b8658807f096432f4039806a18bc1fa8658806b1d6c01a83e90cb100de1cc8326806b00d432986590a2201446be875b20de1ce201ac0230eb610041a0865900ea3fb4194831120b9008e011865e804b178419b84488047199c01a86530eb60f94011825d0dde15d2011c75b0c86008c0128008806b199c01b874104b20ff430085a71cf200d439a83371aaa18bc1ee87c70c86030c26140378012096433383fd0b4e39e439b8ddf041e1d0201ac1ed07fa177405785a71cf21cdc6ef860519521f141b4865b11e218b2018c0c30f8d00960288667015e16dc1c48025018619641948311016a304c05c8f5700f60b02012c189028e01d432c40238b5200946b280230809009632c80510cce02bc3168291007d008e02886430312088c1e880230cb23d4c061851500ea199c2ba8f4117fa0b42011c18907a219647a980750fda199a00fc33713a10036006813c80370004135401987ba1022009c6210f6a1d4a006c0c700020ba2003c519021e09aa002c1db03a9000e11980cb062a0a32000c0b3000205d42fa826104ca00940cb81df035600c400380ef001a178c0018561091a2dd40b6816b0032008c6438ac5024e00145db830d17820ad45224005803232040a686350009003654585f9154d000e018800701de099401281df044a00040d581e1032e17d464380130bc615845c5848d02da2b1401b801f17822edc0af801900460a9c1af800d099a000a003c265004a077c1128031000206ac0f081970bea321c0ba801304c22b0c00d8b450bc600642b08b8b172e013403386350d2618f401a8c77006e31bc01c80b1000e007c63582a70f5e0a4c0af844d1b16315200fc51d035206b42a7801f00c100e656183591b5e0af41558d9f0a9d00de1648158806b008c0b58b7d195a31b417d8c6e806309945f28001004a06ac5a080890032065c2fa8c870bc613145bd804d00ce18d4018812317da057c01a403184ca000401281ad03be08942f18b8b0352004c018801f081100c613285f5190e2f94000802503562d0404481970bc62dec02680670c6a131400c8031006b13341508158806305ac0af8c2502a22fb2012c5e30bea00dc01c8bed02be00941328be500622d040448019190e00d4564804b1ece30dc8528c250a3e0b1415c8c1b171a16ec178404b97ca21a40198cff083a303c1a68c20806b004c12f803700622d04000803504ca0be405181e710d20bb41908315184100d60ba8034807305b40004037800205b42fa803702be099456285f5006e057c0b58ca315c200040ba809903d23db4296853c806f000464e8037004600c413285f5190e00040ba803910b207a4540807f014603bc2468b8b10d20064025811b083a0722025cc870c8e19245be8e2916ea110c5d9403984ca17d400081e7007208040b6807b158900e601b8023006209942fa8c8700721584025821301de123400c82a300762f0420f82b51ece2dd2025c03709a6004c12381cd05c208f437380ef01e639d40c281c28073079c03d4037806209942fa8c870002098400d85e304ca00042fa803702be05b462a403784ca2d1400c8561006e31b40118001007231dc1758a7f18d100e61328c6d168a158400c85f504c2119c1598da71bba0d3c5944037804600040ba85f504c209940518f6703d231dc0b582a318de377415a8da6806b0a84024403184ca00c200dcc290c29000600d8265006a098400985f50242012c01b803900022d14018c0d717b1006e132803504c2004c2fa8121009600dc01c8001168a027401882a109a6314c0fb801b016a01240be8c770aaa0aa41b98c6a8003314c0b284d303ee0684000867b042e191410e8436809717d4132803504c2012c322821d0c31012e2fa8265006a314c0b284d303ee006c00981a1168a012c3b18053172e097c10e82410d1e01c402a84cc8097) (ReplayFast.packedGroup 6 0x6a60a786950ed615fc37481d90b36092c83686730e2e24bc8338fb5028a119c7d9868c83270fc406283370b3207c419280af04960c1433986b30459064617c80590199053e0a08119007e053c4bd895d02c232ba0a7c119029e0f240c8414f832606a40a781188353046427085f30e4635cc3c489248323031413c814f847208c2096c4e107920d741ed831b1f0504663b3803f0eba1d4407bc4e30909036e28d85af1f5237fc22a806904fa0b6a06bc0db01ae0122040c0b103d23c1410940719a02285a016c02d00e1000e001800d01ee18342d785b10b5215ac1e882491af213640a781a904c204b476a8f350101000e07b85b10ab60cf40588003032202e484680d102310646006826e8007000c01a8eff0655028616380a10655047e00a9043003504667a084c705ae09940c840f781ee041208bc58b086104160068015003603fe8218be7038a03e6195808a81ef03447a08265098e047c08e800f201a053a072c1610bd901fe660800e805b03e40168b7101ee2f72017c105005d01c614b8228803b00fc00e404f80ea1a5200ec3dd031a0074120800d01661024072822480570f1411982a4803b0f740158161009e00fc00e807100fe03fc08b82a5203d045e01f892903da166c39587290d56377c37690671f6a119c50e82550a12083c10289eb028a118c4df82af051e0b34183407f80fe030c015804f003a00fc1528af10e4635845cf80611f9901fe6a28001007e02cc20480e5019901c601f83dd144e12dc3918d6100fe030c0388d4480ff01840a0401d805605842708505003a01fc1238d671a8a030c12c892507ee0f2c6a0407f80e2359c6a280c30346402c181892480e3000408b8276803b096c03f8da30b2a000401581610e6a376c80f83c5046634dc25b87370dda377c39c8701009e09dc038801d0f6e07b4106816f041e419c02a8479078101fe01581611b461cd46ed901f078a08cc69b804f1f12388c2b1805704d613ec796402b87ba00ac01f87070c660c8c298865507b6102468a402b809e0f7411f85950a0a138c03f8119048e375c39b86ed0056419c0a4402b8b2a119c23a878f0b22087c7628289002e175c0ba8069005607347774119807e175c0a48259192501fe1ee823f0232388c6a283330bae030c03f84c90e721cd43808df91db2018423384750b1a0a2410f41198646138c1ee823f0b2a14141238dd71d9a119439c84670e023e640e68119078e16342c8821f1dde3b141aa41198a0a013c1ee823f0b2a091c6eb87390d42138c191846509a60bcc28285951bae1cdc6ef847b08f208740cb82430d1e175c240811911c20a747b886290ef508fe01f86970ea2050428282cf078e099c38081171f31013e1ee804f048a08c2027c231007e08740cb84d3047e1a4431b82a307ba0a9c270847d190a1cac39186a11ac234cc6d188c508d22344167800105ea01840278276854f359c6a2847d01b233aa151c03f0533096c12a888c848b00fc31085050c2608740cb862b07ee09646be87390e02188430983f70a0a1d8c3b084d300c61cfc3cf82451db20b2c74f868f08f6046414e42978d6e2e52149c1fd19750a2e2bd857f0ea50a0605984c0827f37b40d78d5b027d04360f1814081f300b407c810d16d509ee38383df0c6500e601c8e8684f30f7c14c8a8884eb074c3284269801a07d41344273867a002a138c39f0792102468f404d89da0bda003c51f0099000e003800284db3d84001400d801a000a130c5270005097614b800283eb07d4001424189fe000a028c0510005003e007800281430284001422f84ea000a111c51f04f5085e1968002842b0ac40014213a036000a0f9c4930005005600a800283d70a2c00141e98872000a0f3c26d000507861db800282f305e400141dd86fe000a01ac0350005076e358800283af2e8400141d59562000a0e4c7310005070e26f8002835b0dbc00141ab9df6000a0d4cbe100050686464800283331c6400141918fc2000a0bec361000505d628f87a482d7077400141658dea000a0afcf9f0005056617e800282af20ac001415386c6000a0a8cc150005053e8228002829b2d7c001414788ba000a09ec3ef000504d628f838a826738cc00141279f56000a092c4b30005048e7d0800282433df4001411f8e8e000a08dcd270005044e10a8002821f3b94001410184e2000a079caed000503be58b800281cf0cbc00140e38922000a06dc48b0005035e2448002818f121c00140bd8a56000a058c519000502ae28b8002814b13dc00140a389e6000a04ec49b0005026629f8002812f14ec001408b8a82000a044c25505c1020e144828080ff07cc00b4071923e0f2c0a4406d83d6158c3b28fc30725019e13180b90ba100260b5800880c711f42b6402d821600b2030c3c706150156271810080a300345764035801a3162011c0bd07f5002615a81528007134c01180090472232c001802307920024276906b0d921b1c35f872d0bda152c73740098046000c1e5802300c2015401f85e500c600244b58051037615c40008d651b5611cc6d983a7024a1bcc01a4051930a019c011400980c616bc61d80510006008c0368d09001101b605783a280c7000c0c1850f00c60d6421d406380a2008c4b5898500c6019e004875712b5018e2d8839711f20ddc04b405580c20154520802300aa)))) (q (q (ReplayFast.packedGroup 6 0xe242cc8129015e007a007c4dd061e003a021c5db05dd00ce2028164800f001c269400993f201640764007800e0f440038033080200fc004853101e2344c1e6843300ea0042019c0070066133c6bc4033800e06dc0038033098e14c407885e5016a01741134033877e17dc1dd40078c0200fc01c803f0066001c008c95504722292003c011000e010c0a781bb0b5200fc2028d8700fa15dc034858b016a019c0678194808715ec0198011007e010c11c845712c9010e2bd88b1210e22ea019c32300660044031840500be001c01f807d029e14c40a883cd0a06342c395872307123584030851b0b5e010c48b895080fb06ec6c380011bd9018e1f283df07d226a2019c3cd09c2004402f803f00ca142403186a10d461cac3828d2b01ca148c2bc8b048023001c01f8033002201a402983230a62033c0598c4680c70f3419184e3188241c44a98ab5114500460198323002101860c1906b047222f2021d06b047222f448b88a28023001c2988011000209942f180f4802317940d78dff04ee05b464d81bf177a01f403d86650022010c09f4033800e16c401f85e5006606ec0008061035e03f419d878d022e3ad41ab4061800e00cc035852e806700cc01f80090472229445d80c502c208e403182ac806700fc0a7828b12e600fc03086a70065018659286e2806700fc4aa82231c91001e01f87a3007e180401c8033007e04b43df800700c104b627080330b6200fc10d800503ca32bc096835d0af20e1c37f8ef30b99086e01f857b195e079652d879c806700fc019806180c20012019c03f01d60a1405781bb000216a410d805f04ee162c05a80670b9a079465f803317ca41947cd841b171611841da81bf150634145f6421b807e1e8a0f2c03f01d6017c818828481d707942654061807e002403081e504361e8a030c03f036e1efc3d1803f001215ec25b872d0c461c8c6b0872b0cba0f2c19183df00c232bc835842501d603a466a8820843705443968623007e00241e6832307ca41420f2c551047a08ec4484151807e34dc00440c9816a079406480b9088200040a841e583b2032403c80b900be162c1cd85c70b96086405a82f90fc62d7410d415180f2017c6b58f350435032603c805f081901e605c8079073a006a03cc05f0aca079402f80790b1602d41cd85650172171c12f882901922d743e840c9843202e43e887e3068d01e602f87c7019202e400d80b51eae02e41ce8f3500f205420ecc0b9003505465ba88690a6a08b2020c9b70eb2282448f82cd0a2a13b4020412182420d2c1104119803a10246e240f78bb60cdc2d386f91269036e0c7818b09b216441dc828902a23c1c1a1868108ce0a3c2cb8450807300e419180090d0a138c32a8531163e0b7a01bc5ad0b1200dc2e68497010d00e6383800981b60524004803901e214c405a8ef50da5036e01c80f10012017c07b8453025202bc06d875d071214c408c40f78a62036c01c800901e203dc05a8c18823302d460940f781e2017c68680a901e203dc08c87730496339a08cc26107121a6a07bc05f09c60f440788b1f082a098c66282df03b1036e2d480390012017c0dd853107a2162c03384148073002401c87590e960f843ba879b0eb20c8c2988405016a305a01cc0090072036c1f683d90d29036e36983db0ed900e600480390da61dcc14d84528073138c01c812902921c4436286c90d7e14242df403980120b3c02f80db0dc61c443aa82550d8604646ef85a90ea607b401c40db8496169c0578193064a04642e0846c801306dc00480db09c608d40d480f70296169423784e31cba01d4133818905ca1d4c3e186a8846b1dd413c86e881b7036c0d4c2550a71036e00484e30352359437783d70002036c07bc76f0d2a18ec3cc80f681b711bc298817509c601d417286a90d4e1abc67d866d1bf21a7c3128e8d01b61b8c3a687530252164c16e907103da152403284ad035d036e03a82cd0a3614242f284e30f3206240e282351a76182c2c68a870cca036c6ad41a98d1a1d24242818281ef06240e34009836e082c00487751b6609aa004c20b1b6609ac0d482670a0e05d41ac84e301ee1b8c50b83c70d561a9436886fd084200242914279890a04a2135c119041a06a42718395090a1d4a133c3f507d21d62130c24b015e301a124c233003a063470280a5048215ac00d81dd0eee021a11fc58b0b5a12ba114c53102ea339a0ccc199003506f64da85cc836704540ba842683531dbc0d4863a833b180c37885a10efd05d6191817483033fac4c540fb8de2060c129838f1d2a274a078c0030646000c5748003007e32ac55a817480b7014c140401981a2006408e828d007e02cc03d890101f5006601f8018805f0344017811d005a098c01f8dc5017203c40d9805a81e30ecc05a80fa805f00b41318db3007e102a016c02d01a200ba016c26f005e00fc065840901e202cc01640f18bf200be01f833301e23cf4059802f03020674204418181e202cc1998f3d005e00fc1e8840881e3384c0598665128102261238181037a351401f8247047e022414c823d016603c20dec059016600fc12381810aa600b20c0c57304ca091c05981bd0c2e134c19981811e7a02240cf8228848b175c13d424385c20964328423f84b60954373422d8a4209da114cb3d020e2d02112c0b50895071672490591cdd) (q (ReplayFast.packedGroup 6 0x534071810101e6133c280816d025e022c22c849d188a37b40998033078a00f4014803511a100a600680f300521c0c27785a1001a03cc2ed8583047a00fc4f789ab030a052c180859d1ce60b4c4b2823313c500fe001800d01e600fc4e1850b066e26dc2058d78807f07b473e87370cda07e410581d90ba900f6001849d001a24cc17083a91206244c441847f07f223d41198cc103b62dba019c003093a00cc49982e11206244c1d888828067000c019870311a100ce0018033006b27dc4318a3b13960a4411e814b191900ce0148c910e4634cc3a28df68053216c41c87e5108d0096001800f175e231c51981730b4207b40128033001a00a401a8a09007a072c05280f3138228ac8248df10e6e0cdc6ef84ab13d900f60018035141228cc0078c910e4634cc7bc403580060094519800f006a072c3e08c9113021c8c065828d1a660f5c6644035801e13b43de89810466092407081a08053000c0b98a33118e00a400740338006009451988c7001e2ebc80580298c220f144c0823300ad00960018a33011209344c0400f801e1e3a00ac707011205242d08dd90e72074c0c2865d009e3522007c0030d2a0524383800f07fe1bec39c86ab009e0b92007c003001e133c0e1814103c6007400a400f80061c1c289849d0292003c39f8015004a02ac2eb86950e1a37dc3f287370da6377c099801f0281009600180a30386135408640158b72000c38381490d2a1de412e870c801f028c0068149000e070c02881010e1a055c34a8c451bda16e400187790e0d001e001814107ba078a002c0a5027a046c07982b902d5000e0038005000600540a04003800a001c001800f007e00a40128033117625cc11c83810ce6355438d4033804a00fc003800d001e00140c98033085210ac4c08125030500ce012803f000a001c0078193112a07b41068337005215ec001846f0b320d642ac86791d0e101412381c8804b00a42bd8007007e003c2cc8005000623d448f8883018a08e40f7833707e20ebc25e84b9004900a6003800500061d64007803f0dc6064c0a4400f800a003c014873e801f00140038003007e003c48f88f509da1214481400f800e00cc136803f0052001400188bb112a22940f8800e806700a400288b0805300cc0028029007e2592014c09f005100ce2d880290b6e001400380b1000600fc0b283d7006625544b9866f015a209c10980a1035500ce0148239000e09b41238e730d7e1cbc3b84029800a1b4c003800500061d6434a803f04da1b8c3cc800f838a003c2424005800e000c01f805f048e001403f84dd014600cc0148189006a07c40e3858d08520b7c31d4035800e000c11a4029806600a4003805f000a01fc0528247000634dc1e687231ac241ac269823b05c207c43ab8034806700cc01f800700be001403f80a3014a01bc001846f0e9a164c16c83df030a39ec3b74033807e00a400380030eae254c014800700be001403f8d370e521cac01f8757014a091c41088ef007a30f44474029800e017c002807f0146029401f8015000601f40d1803300c200a44ae882f131e10a416a40358c76024441b401f841a0162002c005003d0086045817f1715007e0038104800b007c08e805d201a00d42d880df01660374002845b08b20bfa002c01f000e043c1b683710042017402f8067023a06b41318ee1000a00fc006800301a20d4406e825109a61efc1428d4b041a1e7417381cb0c7e1fea033c00701010016003803f002a0014269405d823a007c00385b1001a022c370832b057202cc22d4035800e00340a380d701f1007e00380030efa001c00f8035014a00fc07584d2806b00d40038015003e02ec08a803f001a02c4001809708ce019c003800d01620264187806300ba0f5c0b240678e96114c3b983e70d15018e1e687251a6d00d608e8007006a07ac195405f800e000c03140598b36052c497401f800e0034058801f0146025c01a805903ea047c8064059800e007c0068125002a00fc02c800300fa00cc02f885312f6286411d83d280bf001c0018059002a00fc03e8033003e0034092802909b620ba019c0cf0ea1007e0038015007e016400181a300be1374052807d003e00cc0308067019f1d740ae876880cf001c0018015007e068c03e8061066e32f4362855d001a022c2338b49075a111c2c081ca80c3214c3a8897b0ace284a00fc007002a000c01f807d015e169c0d183e5070e007c118800510a61d444bd8a1302c20a52019c033000e017c1ac800300b20294030840500cd01f6492869b05c2111c47e406786b2001c00a801b016a00fc0b28569211a0014101835a80c33304003800300c2098c031c1d7039101860038359016a000c20282f88067001c00183590ab600ca02fc00700060d64019805d800e0034058809701320b1c00a85af18e2129202cc05f00b2001c0588003001a00fc02e846703ce025c051806080bb0e242cc85b700ba1d343ba8613072a0e042bf8c5f0b850176276805c80c316340b98975039615ec18e405f80b20e241ac80070162000c006803f07ca017c03081e70116025c18784dd0b6e17ec3df80630e92182c30983950f51018e1e6837880c3119c1ac85990712017c003800309d201743a486090c75017e00380030ef901761e685bc80b30f64684803f00b2064c38886c50d56285c374405987b2) (ReplayFast.packedGroup 6 0x11600188a08087000c4064041800621da017c003108900ae00188568053000c4c940238006236a008c0031491003e1e680068013000c2c180070012003c0088845003a00ac2768d2b0e5a188c00c802d0002005470282490ac615ac2848b2b04563a0c21040158006102402d80468023160c0388006801f000c2c1800710520f3469585f10e5641bc4b040098b06001c12d8e151ce1001e0048089000e050400780410b0200a425b87290e4619b4699801107ee3a52008c0030012001c00e81410082003c49988d110c600bc36b4009800600a4008898b00460102003c00f0082160400a800d005200440038435085216dc2c580e70012225447a89090cde03dc4b2833b0b5a30042b8878d136a0d5c03688268013000c02080290796010c00a8019003602740bc85cb018e17142c580b3000e003c2c084290812002413f8121075216ac24180f68087000c00a801901660224020800d0052001c00784350f1a022c2038cc113f20d2440281dd005e16ac28987128083000c00886e30292022438380150052003c1fb8cc90e721cdc2ae8e3d1bbe01040a0801d1f1e16e4386873f161e02ac0f6820d041e119c40b8fad0da50106001870700221b8c0a4802907ee332439b8ddf0e6a00642d08089002a001c222800f0e7e006c0f687d704160cdc40b86d3029607cc38640158006004400a86e3131600a4003817b1bf60d9200ac0030112001c0208707029209142828df70e6e005402185b8802b000c02080148087000c38381490b4200a40038445001e1cfc547833702321b4a020c0030052001c00784290b02010449985090056010c43188d103da03dc08c89f6808700a4167800f030a010a020c37d005100c600180408053000c003801112e600c400c80450052102402d40458006001c00889730062006400e891f001e1d642c08a11086a2b7c1e2823f0083032411040318006001c5088513001e1d644278185034e22ea008c00700221d640078435117608e40204029801e10d40cc40118006001c0088707001e03144808e38802300c400784e7005210a416785130fa600a410e800f00620b3c27385a1085200441f9854c806300a42d08007001e10a416784e90bae1532014c149000e00a448f8dfb120500a60018932804b000c1394007804a00a4022821d006e001a014c003008a00a4012821d001e16040248239006e05041d9804b006101260228025043a00dc0018025043a3342022c0290017000c00540298682009410e85e7001e10d41e880290b5a15c41cb858b037a3252014c003004a0874003809f19a10096001802507ba262c0038141008a23d4668820d121200a2022c00307ba259447a8093076602d401f80af04be302201fc003081500961ee8025006f000c006903f04be05640b8878d04e5009600188f51316003c371802507a216dc20b87390aba10f41418c2b18020322012c00311ea22540f6898b0b42003c3718581086a024c56f84171f020f1439b81f70b16377c1038e87015225942d683970275008e6fd8954801f000c00780250282008c5eb8a33011200740e585130832231a01ac1eb0091008e001800f004a05042bd80231266234401a898b047213b483a81ed041a19b40fd40358006008c0a0857b003a0f74431802f142206142778aff009a1cac36c89ca8047000c0118cd111060f7436588ba8047000c0a085950af6008c10e823903de024c75740238046050401b8035028216542bd808909da144c6e340378046050411e8035003a0f7417086cb109d00d648488f5041a00a600187830f0a23d42ca83590af6024c4aa81810a220ffc39c87370ba630b43558ddf0dda0ad4039816f085e0812011c003028215ec014802319a2242401a87a3047207d44c588f512ca0834842897307a208841c387dd133609a438a82470ce23a1a01ac0030046334401480a30b22050401a803711ea117c3948770806f15ec0fe891309da186c2f740358006008c66881410af600c600189f71266169c4c58093064a0e0450886731aaa00c4723402389a6000c00c83dd080e0dec00e8029014600342c883a90b5602bc05a805b1e5a2f8c59f8bf717de067c011402f80063fd2014c00300522344017801d0d72134a017c003013e262a014c003028200a466884d30006242411c88f512ca083404985951bb219d439b4029800605042ca857b011200747e783a90192402c00c82ba804b003c0128029005e126401a402f805200dc61384fb008a077c035829f036a37fc017856901060ee2017c02909f6077c03581b5031e062c26b802f0256005c19f8bb8806f00a424c803f03be0e0c01b403f8b5a00bc01484fb007e06d426b818b031e06e4722403f8052126401ec06b006b1c2c024402f805213ec0c6802f005a00040d88eef026e01ac0348017050e021c00d400b867a002a019c4e1194900a6001802909c200cc4688863047a00f457f8509030a0f7450880350cc6324201ec0030066234443180291316317476b86bf063100d600182a48067000c01a80290a0a00cc3d1803d0b06024c7c0403d9006355c44a4033806a00a40448ef90e6a376c0198803030a074c3dc88a4806717f40198af0806b000c014893305c20ea444180350112069201ac003005224cc282807711e900ce1e282330961002e03c800a8053000c00680a30386))) (q (q (ReplayFast.packedGroup 6 0x285c346400b80063a5430e876680070004005800f03860004005800f020205340b680ef00060044542805d009e13c402c842b00c2140406e8057030a052c6e582cd05222b643184011800204ca007c00f002a018402f8003009e002c278801101be007c02c80170095007e000825c802f10ac287801f0cf212fa00ac003030a013a008c2cd00ad003e2f080110159000e000800b0006028c00681b1048204e401a40038002002c26b84d1031a063c0c58591000602dc00781c3013210c400b400f80020974005400380020184005804b0266017c2bf820d0005002e04f84e90852001c005801900b60b7c02b400b8002001c005800d014a065c03080a1013a015c188800f09a202ac6f6815504820164029814b002a022c78886e105420ae413b8b3b1946021462a8169017e19a200ac001017a326a007c001001600340f4815f1e220662005c00b00ba003c00a820b1b650056007809f002a0004030804b03da013c23380c70dba016405780891c410056007800b0f1a0172007c00b00ba018402581ed013e013c275842900be08342cd800f015e02240c28015028a081433b80570db20f7402640158002012c030805f041a003c05781ed01121d0c02c80ab0b36013c71f8467161e157438e857c801f0004030805f0b36012c10681ed009e1b5c36e866b08ce11ac3388059024e051406f82048017027c007800b009a0f74057400f813e002c026804b001e013a008c3dd00b5003e2c2806103da0f7424f805b0d0e061c71a400b80c2169c025858503da013c214839f0bbe0cdc36a85590fae19ac33c86b30016017c2c5800100c2169c1ac804b03da033c25d815300b1002e36b80af0112083a000c00b00220004007804c8003002c008804b0002161400a805d0852018400381ed10d500560058011001e00e403985e90ae20e5c05980791d49003e005801107ba00e2000c00b002200e40058011013e00440058073005a000400780eb04ed003e24c803d1ddd002e00581d3030a1424007800707be058a005c00f001600440218583000e32bc017400f801600442698015005a0064007802b046602cc072853101e900560058011015d003e000815a8017003c270801100160054003819700120fa40588ca5010100560058011008a001c27080270a8e0b7c024400b80e6002c2d6800700220054284802307ba01a2013c0710091008e19184e100e60f7c2ff84fd070e1bfc2c58bf10a4500560058023005a000400c80148047065c1a080cb04120f0c1eb80088017001c007800b09c2004403985b70122020c043858315e21cac39687010c46008c04980e30a120154191822b0a5210842128169017e0ad435d402380160044037800f0065002e007802309c20d6400385ed0e4634cc6b0800b0022009c071807d199602d465f8066804f0d64003800b09c2004438880db01d9008e008858306b2008c00580688047001c2c085830022008c27083d909fa0c8c38886ff0d8a1a847b182830a123bac10f40118a0a00c4003801101ee0f3406480470b3e42241f186610e721cdc39d85490a961c046ef86050c46009c3a7832307423b647cc8421011e220433f82571d0d011e06480f7008e00c445740c9800e00441e680f7008e00c42c18af10cc21c8c69980c9011210fc4b140c98022160c00383cd0cc203dc023803120162442023c0c9048e01cc2d6800708e21ce4380858b008d03de06483dd012d0326003850504b611c439c8701019209bc0e68f988193001c1918115000e096c0088505079a1202008c00704b611c439c8701133203dc06480110baa01ca07bc073000e096c23887390e02004476c84670749004612d800707d608a4131853102ea345407e801101f101963b7876b1ffa173a018c03106fa03dc082876e8063001c167808908e21ce438080730b1600c42d68047872e26642e6403181120f5435184710e7200b4000801906fa0e7c28285dd00fa00c455683c5127e17ac271832305ea019402341058672001a07bc00706360b4c16140df811206a206dc0670dbe01a2062c0131dae419c09440c190821d9c11d895c80e7001c298832301ee037c171823300720fac68a803f01fa036c662857304ca09dc0b38359000e0fac062832309c611c456d87390e761aac31181b301820ad42dd87970f2a1d9c03986ba81b714c4003832301be03dc11982e300720fac68a80fd04c6339c06d80b3183103f601f8007082a0dc44348053094503e60598b7281bf037c00383230a6202cc07a40f780f202ec68a40f5832200445b940db818a042c12981070ede1d74166831306121ab425a40038006036a079c003048503c6001824481db000c09a40eb800609d2073c00304e1039600189d68027000c00940e380060dea06ec00302110346001870e819f000c35a40c58006123a05dc003120102c60018542815f000c2ec40ad80061112054c00310650286001878a813f000c3c3409d80061e0204cc0030b69025e001825e8127000c4b84091800622e2043c0030f65020e00187b08103000c4b0407f8006269203ec003080d01e6001840880df000c48e406d80061e4a035c0030f2101a600188c480cf000c494406180061b9a02fc0030d2d0176001868880b7000c342405980061a0202bc0030ca9013e0018650809b000c319404b80061882024c0031159) (ReplayFast.packedGroup 5 0x34cc69585450c0d002e0008277039e07441e6807f00da01ac69b80630e521cb4187831f0dda188c04581e10846119c06b8029071a060c1c98887164e00ea002c001001a003c04580050166002c1cb80b90006001c00d8219079a1f8c01f89f2801f00141cb80b90b96006a005c34f000b00140088024800b00042c5800d000a0d2c005811d211a085415f811280170014003800b001e01e4209400f8002162c0ea809b00f209fc112400b800a14bc03e80b501b20332002c007002e00042c5800d023a08540be81430225000e00380130006096c1ea86c70046001407883c70756030c0058397016601f405c834f06a5002e000800304b60f5436386eb0aae41ac208858b03aa144c00587371bbe005400c801b04160004001841107aa1bac2ab858b03aa144c00587371bbe0cd467d80b3001e000c0138b5b0ee5009e2d680a70f1900560018453025212ac0c1401380460014078861300260052011c00501e2001c01187510006096c74a87390d56285c31d40238002001c06f80230036003407f402380060f54363906b0c460f1c08a80190e4e1dba00fc0190166064200bc079081d0056000874d00061dd42d08097045e144c73c87490e721cdc0a5850c80270004001877504b2168400c801b1cf2082c39b8ddf125e05140a580ef0e91004600083d10b5a162c0f9839701660daa002c00107ba00dc1ee801307ba0012005c00307d60234390877e800b0004005800700060fac006800504b600440948ffd0d7e129c39e81730e4204943bf40118006065c00886870e6e1bec03240118002000c12d800707d600340cb80110e6a355476b80150202055c0998211012e019401f86e4802b00043028ddf0db607b4001825b05b22c3c23380170f1a114c30f8145002a03bc0c1401588ce082c2ea838700061684100844f06ce005200bc1ed1d0e00563c68452802300040038003011a14040e186fb0cda07b400885870b0a04c40ff4011846e1dba005c005000200340cb82770016032c00c8ec709a6006c0cd819f02ee30cc6298b4b01d202545cc400b8002001c00183eb04b6002c39b87351bbe1bb46aa8ed70eba04a42ca80c5041a07b4107820508ce114c0a281270525001600b80050002000c1708007002a0fac7a3858f0e7204f4355828f09ca173a002c001002e000c00380050a260fac0ce87390e6e377c0084017802e1da400182e103fa0f742c94017803a001c00183eb04b6002c39c86ab142e1eea00ac2e103da001c00183eb01e61c8439b8ddf0e721aac2e782e10006001c25084ab0bd500460008007014a0144355800f01be000c50b86e903da1f14255876c801f)) (q (ReplayFast.packedGroup 4 0xc2698013047201240018757000d004e000800b00360014006801320862f9c00f807b00f2032c19580208027004400180070eae0202008c005000608c42698239047a01fc00e8040801f134c00383eb000e0fa4001800f005e08f4024400f80020014005800d04de007404b400b800200340018007023a006400583d701a202ec1f483eb0682020410b80d501a6134c341823b1bfe00ba005c00f000a000c003801109a600040068277033e08ec27781970032047408a83cd077a002c060825b185d00460008501099e003400380050006006413b800f002201d40e0801316ce01dc39a8d3912b9004e00c842d0101004608e807b001e2f1c03c8011167a034c0708f3e802300040068277033e134a007c00100320474002800f015601ec0088013002a01d459e80170152093c04b8bb0802f00040068277023a01ec00c811501f6096c39d8bb10c82098c08884d3092a2e9200ac5c9005d004e0078011023a01ec0038003099e034c0708f3f01ce01e471288368023000408e807b000e000c267800d079a37b42d980e11e7e01e4081400f8002047400781ab201a048a007c0010032047408a8005001a000c0038011061e003a008c0010116078406b81cb1fe6003c39183111a6603ec017400f879a018c212882f00821b3c36682531bb6) (ReplayFast.packedGroup 1 0x1001e001400184d3046208f400440018022003c0058003000e000400683cd09da0f3c61740118022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25737 : (runProg 6 (evenMask 217) (s25737,get4 s25737 0) p25737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h64 h74 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s25737 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5080 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1349,Z5812,Z1349,Z1349⟩,⟨Z2439,(R Z7253 u94 94),Z2439,Z2439⟩,Z3211⟩,⟨⟨(R u4 Z335 4),(R (R Z5319 u90 90) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1706,Z6065,Z1706,Z1706⟩,⟨Z2693,(R (R Z7556 u64 64) u128 128),Z2693,Z2693⟩,Z3586⟩,⟨⟨(R u15 Z719 15),(R Z5430 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1990,(R (R (R Z6566 u64 64) u94 94) u128 128),Z1990,Z1990⟩,⟨Z2806,(R (R Z7826 u64 64) u128 128),Z2806,Z2806⟩,Z3829⟩,⟨⟨Z1018,(R Z5566 u112 112),Z1018,Z1018⟩,⟨Z2239,Z6926,Z2239,Z2239⟩,(R u57 Z2951 57),(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5104 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1469,Z5833,Z1469,Z1469⟩,⟨(R Z2475 u64 64),(R (R Z7289 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3335⟩,⟨⟨(R u68 Z378 68),(R Z5339 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1818,(R (R Z6232 u64 64) u128 128),Z1818,Z1818⟩,⟨Z2714,(R (R Z7631 u64 64) u128 128),Z2714,Z2714⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R Z5482 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z2042 38),(R (R Z6670 u64 64) u128 128),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2878,(R (R Z7852 u64 64) u128 128),Z2878,Z2878⟩,Z3868⟩,⟨⟨Z1093,Z5583,Z1093,Z1093⟩,⟨Z2302,(R (R Z6981 u64 64) u128 128),Z2302,Z2302⟩,(R u57 Z3012 57),(R Z4544 u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5145 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5849 u112 112),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2599,Z7367,Z2599,Z2599⟩,Z3465⟩,⟨⟨(R u4 Z566 4),(R Z5394 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1859 68),(R (R Z6346 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3735⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5500 u91 91),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u121 Z2121 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2910 u128 128),(R Z4161 u112 112)⟩,⟨⟨(R u23 Z1137 23),(R (R Z5732 u103 103) u112 112),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2346,(R (R Z7030 u64 64) u128 128),Z2346,Z2346⟩,(R Z3075 u64 64),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5176 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1637 96),Z5870,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2662,(R Z7450 u94 94),Z2662,Z2662⟩,Z3543⟩,⟨⟨(R u78 Z693 78),(R Z5410 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u38 Z1928 38),(R (R Z6448 u64 64) u128 128),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u53 Z2755 53),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3784⟩,⟨⟨(R u4 Z980 4),(R Z5541 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2207,(R (R Z6873 u64 64) u128 128),Z2207,Z2207⟩,(R u121 Z2933 121),(R Z4305 u90 90)⟩,⟨⟨(R u96 Z1223 96),(R Z5752 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2406,Z7198,Z2406,Z2406⟩,(R u57 (R u53 Z3123 53) 57),Z4711⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5085 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1367,(R Z5817 u112 112),Z1367,Z1367⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z7262,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z345 4),(R (R Z5324 u90 90) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u106 Z1746 106),(R (R Z6098 u64 64) u128 128),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2698,(R (R Z7587 u64 64) u128 128),Z2698,Z2698⟩,Z3594⟩,⟨⟨(R u15 Z723 15),(R (R Z5460 u91 91) u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z2001,Z6630,Z2001,Z2001⟩,⟨(R u53 (R u23 Z2810 23) 53),(R (R Z7832 u64 64) u128 128),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3833⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),(R Z5570 u112 112),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2248,Z6933,Z2248,Z2248⟩,(R u121 Z2974 121),Z4400⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5109,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1473,Z5837,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7298,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3351⟩,⟨⟨Z493,(R (R Z5370 u90 90) u103 103),Z493,Z493⟩,⟨(R u4 Z1828 4),Z6294,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2718,(R Z7649 u94 94),Z2718,Z2718⟩,Z3683⟩,⟨⟨(R u65 Z851 65),(R Z5487 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6678,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,(R Z2883 u64 64),Z3876⟩,⟨⟨Z1103,(R Z5717 u103 103),Z1103,Z1103⟩,⟨Z2318,(R Z6998 u94 94),Z2318,Z2318⟩,(R u121 Z3026 121),Z4604⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z5159,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u23 Z1564 23),Z5853,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2610,(R (R Z7391 u64 64) u128 128),Z2610,Z2610⟩,Z3472⟩,⟨⟨(R u78 Z634 78),(R (R Z5398 u90 90) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1864 68),(R Z6364 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R (R Z7731 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3741⟩,⟨⟨(R u23 Z930 23),(R Z5505 u91 91),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6800,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,(R u57 Z2917 57),Z4184⟩,⟨⟨(R u23 Z1154 23),(R (R Z5736 u103 103) u112 112),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2351,(R (R Z7036 u64 64) u128 128),Z2351,Z2351⟩,Z3092,(R Z4663 u112 112)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z5180,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5970,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2667,(R (R Z7467 u64 64) u128 128),Z2667,Z2667⟩,Z3550⟩,⟨⟨(R u15 Z707 15),(R Z5415 u90 90),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u38 Z1935 38),Z6486,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R (R Z7790 u64 64) u128 128),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,Z3791⟩,⟨⟨(R u4 Z989 4),Z5554,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2215,Z6901,Z2215,Z2215⟩,(R u121 Z2937 121),(R (R Z4328 u91 91) u103 103)⟩,⟨⟨(R Z1231 u87 87),Z5794,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u15 Z2410 15),(R (R Z7214 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R u121 (R u117 Z3149 117) 121),Z4721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5091 u91 91) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1404,(R Z5822 u112 112),Z1404,Z1404⟩,⟨Z2458,(R (R Z7277 u64 64) u128 128),Z2458,Z2458⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z352 4),(R Z5331 u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1782,Z6182,Z1782,Z1782⟩,⟨Z2703,Z7599,Z2703,Z2703⟩,Z3602⟩,⟨⟨(R u15 Z729 15),(R Z5473 u91 91),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u38 Z2032 38),Z6646,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u53 Z2820 53),Z7838,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3841⟩,⟨⟨(R u117 Z1067 117),Z5575,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2266 u42 42),Z6940,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 (R u106 Z2980 106) 121),Z4417⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5113,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1497 u94 94),(R Z5841 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7306 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3357⟩,⟨⟨Z517,(R (R Z5383 u90 90) u112 112),Z517,Z517⟩,⟨(R u4 Z1836 4),Z6306,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3691⟩,⟨⟨Z882,(R (R Z5492 u91 91) u112 112),Z882,Z882⟩,⟨(R (R Z2081 u103 103) u112 112),Z6694,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,Z2897,Z3880⟩,⟨⟨(R Z1124 u94 94),(R Z5722 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2322,(R (R Z7008 u64 64) u128 128),Z2322,Z2322⟩,(R u121 Z3037 121),Z4617⟩⟩,⟨⟨⟨(R u1 Z182 1),Z5166,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u23 Z1568 23),Z5860,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2634,(R (R Z7397 u64 64) u128 128),Z2634,Z2634⟩,Z3505⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z5402 u90 90) u112 112),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u53 Z1883 53),Z6406,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2745 117),(R Z7749 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3761⟩,⟨⟨(R Z966 u87 87),(R Z5533 u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R (R Z6828 u64 64) u128 128),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,(R u57 Z2922 57),(R Z4283 u90 90)⟩,⟨⟨(R u23 Z1185 23),(R Z5743 u103 103),(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7182,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R Z3101 u128 128),(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u23 (R u15 Z289 15) 23),Z5185,(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6006,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2673,Z7483,Z2673,Z2673⟩,Z3572⟩,⟨⟨(R u15 Z711 15),(R Z5422 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u38 Z1945 38),Z6526,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R Z7802 u64 64) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3803⟩,⟨⟨(R u68 Z1004 68),Z5558,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2222,Z6908,Z2222,Z2222⟩,(R u121 Z2942 121),(R Z4353 u91 91)⟩,⟨⟨(R u57 Z1248 57),(R Z5798 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u15 Z2414 15),Z7236,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R Z3181 u64 64),Z4728⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5098 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1438 96),Z5829,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2465,(R (R Z7282 u64 64) u128 128),Z2465,Z2465⟩,Z3263⟩,⟨⟨(R u68 Z366 68),(R Z5335 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1813 u103 103),Z6218,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2707,Z7620,Z2707,Z2707⟩,Z3642⟩,⟨⟨(R u15 Z767 15),(R Z5478 u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2036,Z6654,Z2036,Z2036⟩,⟨(R u117 Z2834 117),(R (R Z7845 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3860⟩,⟨⟨Z1081,Z5579,Z1081,Z1081⟩,⟨Z2276,(R (R Z6958 u64 64) u128 128),Z2276,Z2276⟩,(R u57 Z3002 57),(R (R Z4528 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5141 u103 103) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1507,(R Z5845 u112 112),Z1507,Z1507⟩,⟨Z2581,(R (R Z7352 u64 64) u128 128),Z2581,Z2581⟩,Z3422⟩,⟨⟨(R u4 Z554 4),(R Z5389 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1851 68),Z6326,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),(R (R Z7686 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3727⟩,⟨⟨Z903,(R Z5496 u91 91),Z903,Z903⟩,⟨(R u57 Z2099 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z2906 u128 128),Z3884⟩,⟨⟨(R Z1128 u94 94),(R Z5728 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2336,Z7023,Z2336,Z2336⟩,Z3068,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5172 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u15 Z1572 15),Z5865,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2646,(R Z7434 u94 94),Z2646,Z2646⟩,Z3538⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R Z5406 u90 90),(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u117 Z1917 117),Z6423,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),(R Z7760 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3776⟩,⟨⟨Z970,(R Z5537 u103 103),Z970,Z970⟩,⟨Z2189,(R (R Z6862 u64 64) u128 128),Z2189,Z2189⟩,(R u57 Z2929 57),(R Z4296 u90 90)⟩,⟨⟨(R Z1208 u32 32),(R Z5748 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2402,Z7190,Z2402,Z2402⟩,Z3105,Z4696⟩⟩,⟨⟨⟨(R (R Z329 u79 79) u103 103),Z5192,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u65 Z1689 65),(R (R Z6028 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,(R (R Z7511 u64 64) u128 128),Z2683,Z2683⟩,Z3579⟩,⟨⟨(R u15 Z715 15),(R Z5426 u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u38 Z1950 38),(R Z6550 u94 94),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u117 Z2784 117),(R (R Z7814 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3809⟩,⟨⟨(R u68 Z1012 68),Z5562,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2233,Z6914,Z2233,Z2233⟩,Z2946,(R Z4359 u91 91)⟩,⟨⟨Z1310,Z5802,Z1310,Z1310⟩,⟨Z2418,(R (R Z7247 u64 64) u128 128),Z2418,Z2418⟩,(R (R Z3206 u94 94) u128 128),(R (R Z5073 u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5081 u90 90) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1358,Z5814,Z1358,Z1358⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7254 u94 94),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1712,Z6074,Z1712,Z1712⟩,⟨Z2694,(R (R Z7565 u64 64) u128 128),Z2694,Z2694⟩,Z3589⟩,⟨⟨(R u15 Z720 15),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1995,(R (R (R Z6568 u64 64) u94 94) u128 128),Z1995,Z1995⟩,⟨(R u53 Z2807 53),Z7827,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3830⟩,⟨⟨Z1023,(R Z5567 u112 112),Z1023,Z1023⟩,⟨Z2240,Z6928,Z2240,Z2240⟩,(R u57 Z2953 57),(R Z4393 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5106,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1470,Z5834,Z1470,Z1470⟩,⟨(R Z2477 u64 64),(R (R Z7291 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3337⟩,⟨⟨(R u68 Z379 68),(R (R Z5365 u90 90) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1822 4),Z6234,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,(R (R Z7632 u64 64) u128 128),Z2715,Z2715⟩,Z3677⟩,⟨⟨(R u65 Z840 65),(R Z5484 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z2044 38),(R (R Z6672 u64 64) u128 128),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R Z2880 u64 64),Z3873⟩,⟨⟨Z1098,Z5584,Z1098,Z1098⟩,⟨Z2308,(R Z6982 u94 94),Z2308,Z2308⟩,(R u57 Z3013 57),(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5146 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5850 u112 112),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2602,(R (R Z7369 u64 64) u128 128),Z2602,Z2602⟩,Z3467⟩,⟨⟨Z599,(R Z5395 u90 90),Z599,Z599⟩,⟨(R u68 Z1860 68),(R (R Z6348 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z7720,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3737⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R Z5501 u91 91),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R u121 Z2123 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2911 u128 128),(R Z4164 u112 112)⟩,⟨⟨(R u23 Z1146 23),(R (R Z5733 u103 103) u112 112),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2347,Z7031,Z2347,Z2347⟩,Z3076,(R Z4656 u112 112)⟩⟩,⟨⟨⟨Z225,(R Z5177 u112 112),Z225,Z225⟩,⟨(R u96 Z1638 96),Z5871,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2663,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2663,Z2663⟩,Z3546⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R Z5412 u90 90),(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨(R u38 Z1929 38),(R Z6454 u94 94),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z7775 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3786⟩,⟨⟨(R u4 Z982 4),Z5551,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2210,Z6878,Z2210,Z2210⟩,(R u121 Z2934 121),(R Z4307 u90 90)⟩,⟨⟨Z1224,(R Z5789 u112 112),Z1224,Z1224⟩,⟨Z2407,Z7199,Z2407,Z2407⟩,(R u121 (R u117 Z3136 117) 121),Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5086 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1394,(R Z5819 u112 112),Z1394,Z1394⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R Z7264 u64 64) u128 128),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,Z3237⟩,⟨⟨(R u4 Z346 4),(R (R Z5325 u90 90) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u106 Z1752 106),(R (R Z6100 u64 64) u128 128),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2699,(R Z7588 u94 94),Z2699,Z2699⟩,Z3595⟩,⟨⟨(R u15 Z724 15),(R (R Z5461 u91 91) u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z2002,Z6634,Z2002,Z2002⟩,⟨(R u53 Z2817 53),Z7834,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3835⟩,⟨⟨(R u117 Z1056 117),(R Z5571 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2249,Z6934,Z2249,Z2249⟩,(R u121 (R u106 Z2975 106) 121),Z4404⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5110,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1485,(R Z5838 u112 112),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7301,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3352⟩,⟨⟨(R u15 Z500 15),(R (R Z5371 u90 90) u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u4 Z1831 4),Z6298,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3684⟩,⟨⟨(R u65 Z854 65),(R (R Z5488 u91 91) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6682,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,Z2891,Z3877⟩,⟨⟨Z1114,(R (R Z5718 u103 103) u112 112),Z1114,Z1114⟩,⟨Z2319,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2319,Z2319⟩,(R u121 Z3027 121),Z4609⟩⟩,⟨⟨⟨Z175,Z5162,Z175,Z175⟩,⟨(R u15 Z1565 15),Z5855,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2611,Z7392,Z2611,Z2611⟩,Z3489⟩,⟨⟨(R u78 Z635 78),(R (R Z5399 u90 90) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1871,Z6394,Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R (R Z7732 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩,⟨⟨(R u23 Z935 23),(R Z5506 u91 91),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R (R Z6805 u64 64) u128 128),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,(R u57 Z2918 57),(R (R Z4256 u90 90) u91 91)⟩,⟨⟨(R u23 Z1155 23),(R (R Z5737 u103 103) u112 112),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u38 Z2356 38),Z7173,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3098,(R Z4664 u112 112)⟩⟩,⟨⟨⟨(R u78 Z268 78),Z5181,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5974,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2668,(R (R Z7473 u64 64) u128 128),Z2668,Z2668⟩,Z3563⟩,⟨⟨(R u15 Z708 15),(R Z5416 u90 90),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u38 Z1937 38),(R (R Z6490 u64 64) u128 128),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u53 Z2760 53),(R (R Z7793 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3792⟩,⟨⟨(R u4 Z990 4),Z5555,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2216,Z6902,Z2216,Z2216⟩,(R u121 Z2938 121),(R Z4340 u91 91)⟩,⟨⟨Z1235,Z5795,Z1235,Z1235⟩,⟨(R u15 Z2411 15),Z7215,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3158,Z4723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5094 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1415 u32 32),Z5825,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2459,Z7278,Z2459,Z2459⟩,(R Z3259 u128 128)⟩,⟨⟨(R u4 Z353 4),(R Z5332 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1789,Z6190,Z1789,Z1789⟩,⟨Z2704,Z7601,Z2704,Z2704⟩,Z3620⟩,⟨⟨(R u15 Z731 15),(R (R Z5474 u91 91) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z2033 38),Z6647,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R (R Z7839 u64 64) u128 128),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3854⟩,⟨⟨(R u117 Z1069 117),Z5576,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2268 u42 42),Z6942,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z2999,Z4419⟩⟩,⟨⟨⟨(R u4 Z150 4),Z5114,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1498 u94 94),(R Z5842 u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7319 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3373⟩,⟨⟨(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R Z5386 u90 90),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91)⟩,⟨(R u4 Z1837 4),(R Z6310 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3718⟩,⟨⟨Z885,(R (R Z5493 u91 91) u112 112),Z885,Z885⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z6698 u64 64) u128 128),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z2898,Z3881⟩,⟨⟨Z1125,(R Z5723 u103 103),Z1125,Z1125⟩,⟨Z2323,(R (R Z7015 u64 64) u128 128),Z2323,Z2323⟩,(R u121 Z3039 121),Z4619⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5169,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u15 Z1569 15),Z5862,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2635,(R (R Z7410 u64 64) u128 128),Z2635,Z2635⟩,Z3531⟩,⟨⟨(R u78 Z680 78),(R Z5403 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u53 Z1885 53),(R Z6410 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),(R Z7751 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3762⟩,⟨⟨(R Z967 u91 91),(R Z5534 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 (R u74 Z2178 74) 106),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,(R u57 Z2926 57),(R (R Z4285 u90 90) u112 112)⟩,⟨⟨(R u23 Z1186 23),(R Z5744 u103 103),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u78 Z2384 78),Z7184,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3102,Z4676⟩⟩,⟨⟨⟨(R u15 Z290 15),Z5187,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6010,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2674,(R (R Z7485 u64 64) u128 128),Z2674,Z2674⟩,Z3574⟩,⟨⟨(R u15 Z712 15),(R Z5423 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u38 Z1946 38),(R (R Z6530 u64 64) u128 128),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u117 Z2780 117),Z7805,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3805⟩,⟨⟨(R u68 Z1006 68),(R Z5559 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2224,Z6910,Z2224,Z2224⟩,(R u121 Z2943 121),(R Z4355 u91 91)⟩,⟨⟨(R u121 Z1279 121),(R Z5799 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2415,(R (R Z7237 u64 64) u128 128),Z2415,Z2415⟩,(R Z3182 u64 64),Z4729⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5099 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),Z5830,(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨Z2467,(R (R Z7286 u64 64) u128 128),Z2467,Z2467⟩,Z3317⟩,⟨⟨(R u68 Z367 68),(R Z5336 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1814 u103 103),Z6222,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2709,(R (R Z7622 u64 64) u128 128),Z2709,Z2709⟩,Z3645⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5479 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z2038,Z6658,Z2038,Z2038⟩,⟨(R u117 Z2843 117),(R (R Z7847 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3861⟩,⟨⟨Z1087,Z5580,Z1087,Z1087⟩,⟨(R u106 Z2282 106),Z6962,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u57 Z3003 57),(R Z4532 u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5142 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1509,(R Z5846 u112 112),Z1509,Z1509⟩,⟨Z2582,(R Z7353 u94 94),Z2582,Z2582⟩,Z3424⟩,⟨⟨(R u4 Z555 4),(R (R Z5390 u90 90) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1853 68),Z6330,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3729⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z5497 u91 91),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6712 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z2907 u128 128),Z3885⟩,⟨⟨(R u23 Z1130 23),(R Z5729 u103 103),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2342,Z7024,Z2342,Z2342⟩,Z3072,Z4644⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5173 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u23 (R u15 Z1573 15) 23),Z5866,(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2649,(R (R Z7443 u64 64) u128 128),Z2649,Z2649⟩,Z3539⟩,⟨⟨(R u78 Z687 78),(R Z5407 u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6430,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2752 117),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3778⟩,⟨⟨(R u4 Z973 4),(R Z5538 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2194,(R (R Z6868 u64 64) u128 128),Z2194,Z2194⟩,(R u121 Z2930 121),(R Z4301 u90 90)⟩,⟨⟨(R u96 Z1219 96),(R Z5749 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2403,(R Z7192 u94 94),Z2403,Z2403⟩,(R u57 (R u53 Z3110 53) 57),Z4704⟩⟩,⟨⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z5313 u90 90) u91 91),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u65 Z1692 65),Z6034,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2684,(R Z7522 u94 94),Z2684,Z2684⟩,Z3582⟩,⟨⟨(R u15 Z716 15),(R Z5427 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1982,(R Z6554 u94 94),Z1982,Z1982⟩,⟨(R u117 Z2786 117),(R (R Z7816 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3823⟩,⟨⟨(R u68 Z1013 68),Z5563,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2236,(R (R Z6916 u64 64) u128 128),Z2236,Z2236⟩,(R u57 Z2947 57),(R Z4363 u91 91)⟩,⟨⟨(R Z1311 u10 10),Z5807,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u15 Z2419 15),(R Z7248 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R (R Z3207 u94 94) u128 128),(R Z5074 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5082 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1363,Z5815,Z1363,Z1363⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z7256 u64 64) u94 94) u128 128),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z340 4),(R (R Z5321 u90 90) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1736 u42 42),Z6075,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2695,Z7576,Z2695,Z2695⟩,Z3591⟩,⟨⟨(R u15 Z721 15),(R (R Z5458 u91 91) u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1998,Z6578,Z1998,Z1998⟩,⟨(R u53 Z2808 53),(R (R Z7829 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3831⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),(R Z5568 u112 112),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2241,Z6929,Z2241,Z2241⟩,(R u57 Z2955 57),(R Z4395 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5107,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1471,Z5835,Z1471,Z1471⟩,⟨(R Z2478 u64 64),(R (R Z7292 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3339⟩,⟨⟨Z384,(R (R (R Z5366 u90 90) u103 103) u112 112),Z384,Z384⟩,⟨(R u4 Z1825 4),Z6274,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2716,Z7641,Z2716,Z2716⟩,Z3680⟩,⟨⟨(R u65 Z845 65),(R Z5485 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z2046 38),Z6674,(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R Z2881 u64 64),Z3874⟩,⟨⟨Z1100,Z5585,Z1100,Z1100⟩,⟨Z2313,(R (R Z6991 u64 64) u128 128),Z2313,Z2313⟩,(R u57 Z3014 57),(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5147 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1525 u14 14),(R Z5851 u112 112),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2607,(R (R Z7382 u64 64) u128 128),Z2607,Z2607⟩,Z3470⟩,⟨⟨(R u15 Z615 15),(R Z5396 u90 90),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u68 Z1862 68),Z6354,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3738⟩,⟨⟨Z917,(R Z5503 u91 91),Z917,Z917⟩,⟨(R u121 Z2126 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2914 57),Z4168⟩,⟨⟨(R u23 Z1151 23),(R (R Z5734 u103 103) u112 112),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2348,(R (R Z7033 u64 64) u128 128),Z2348,Z2348⟩,Z3087,(R Z4660 u112 112)⟩⟩,⟨⟨⟨Z228,Z5178,Z228,Z228⟩,⟨(R u96 Z1640 96),Z5872,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2665,Z7458,Z2665,Z2665⟩,Z3547⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5413 u90 90),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u38 Z1931 38),(R Z6456 u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u53 Z2757 53),(R (R Z7781 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3787⟩,⟨⟨(R u4 Z984 4),(R Z5552 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2212,(R (R Z6880 u64 64) u128 128),Z2212,Z2212⟩,(R u121 Z2935 121),(R Z4308 u90 90)⟩,⟨⟨(R u96 Z1226 96),Z5792,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u15 Z2408 15),(R (R Z7201 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R u121 (R u117 Z3142 117) 121),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5087 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1398,(R Z5820 u112 112),Z1398,Z1398⟩,⟨(R (R Z2453 u79 79) u103 103),Z7268,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3256⟩,⟨⟨(R u4 Z347 4),(R (R Z5326 u90 90) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1761 u66 66) u102 102),Z6170,(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨Z2700,(R Z7590 u94 94),Z2700,Z2700⟩,Z3596⟩,⟨⟨(R u15 Z725 15),(R (R Z5462 u91 91) u103 103),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z2003,Z6638,Z2003,Z2003⟩,⟨(R u53 Z2818 53),(R (R Z7836 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3837⟩,⟨⟨(R u117 Z1058 117),Z5572,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2261,(R Z6936 u94 94),Z2261,Z2261⟩,(R u121 Z2977 121),Z4408⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5111,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1495 u94 94),(R Z5839 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7303,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3353⟩,⟨⟨(R u15 Z506 15),(R (R Z5372 u90 90) u103 103),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u4 Z1833 4),Z6301,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3686⟩,⟨⟨Z859,(R (R Z5490 u91 91) u112 112),Z859,Z859⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z6686 u64 64) u128 128),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,Z2892,Z3878⟩,⟨⟨Z1115,(R Z5719 u103 103),Z1115,Z1115⟩,⟨Z2320,Z7003,Z2320,Z2320⟩,(R u121 Z3028 121),Z4611⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5163,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1566,Z5857,Z1566,Z1566⟩,⟨Z2613,(R (R Z7394 u64 64) u128 128),Z2613,Z2613⟩,Z3491⟩,⟨⟨Z645,(R (R Z5400 u90 90) u112 112),Z645,Z645⟩,⟨(R u53 (R u38 Z1874 38) 53),(R (R Z6398 u64 64) u128 128),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u117 Z2743 117),(R Z7736 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3758⟩,⟨⟨Z941,(R Z5507 u91 91),Z941,Z941⟩,⟨(R u106 Z2173 106),(R (R Z6817 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z2920 57),(R (R Z4272 u90 90) u103 103)⟩,⟨⟨Z1182,(R Z5738 u103 103),Z1182,Z1182⟩,⟨(R u38 Z2362 38),(R Z7178 u94 94),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R Z3099 u128 128),(R Z4665 u112 112)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u102 102),Z5182,(R (R Z277 u66 66) u102 102),(R (R Z277 u66 66) u102 102)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5982,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2671,(R (R Z7478 u64 64) u128 128),Z2671,Z2671⟩,Z3566⟩,⟨⟨(R u15 Z709 15),(R Z5417 u90 90),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u38 Z1939 38),(R (R Z6492 u64 64) u128 128),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R (R Z7795 u64 64) u128 128),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,Z3799⟩,⟨⟨(R u68 Z999 68),Z5556,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2220,Z6905,Z2220,Z2220⟩,(R u121 Z2939 121),(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u57 Z1239 57),(R Z5796 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2412,(R (R Z7226 u64 64) u128 128),Z2412,Z2412⟩,(R Z3179 u64 64),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5095 u91 91) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1419 u32 32),Z5826,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2461,Z7279,Z2461,Z2461⟩,(R Z3260 u128 128)⟩,⟨⟨(R u68 Z361 68),(R (R Z5333 u90 90) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1799,Z6206,Z1799,Z1799⟩,⟨Z2705,(R (R Z7604 u64 64) u128 128),Z2705,Z2705⟩,Z3633⟩,⟨⟨Z758,(R Z5475 u91 91),Z758,Z758⟩,⟨(R u38 Z2034 38),(R (R Z6650 u64 64) u128 128),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R (R Z7841 u64 64) u128 128),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3858⟩,⟨⟨(R Z1070 u87 87),Z5577,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u106 Z2270 106),Z6943,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u57 Z3000 57),(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5139 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1499,(R Z5843 u112 112),Z1499,Z1499⟩,⟨Z2560,(R (R Z7331 u64 64) u128 128),Z2560,Z2560⟩,Z3375⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z5387 u90 90),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u4 Z1838 4),Z6318,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z7682,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3719⟩,⟨⟨Z890,(R Z5494 u91 91),Z890,Z890⟩,⟨Z2083,(R (R Z6705 u64 64) u128 128),Z2083,Z2083⟩,Z2901,Z3882⟩,⟨⟨(R Z1126 u94 94),(R Z5724 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2325,Z7019,Z2325,Z2325⟩,(R Z3050 u91 91),(R Z4621 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5170,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u23 (R u15 Z1570 15) 23),Z5863,(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2639,(R (R Z7422 u64 64) u128 128),Z2639,Z2639⟩,Z3534⟩,⟨⟨(R u78 Z682 78),(R Z5404 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u53 Z1887 53),Z6416,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2748 117),(R Z7755 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3763⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5535 u103 103) u112 112),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R (R Z6855 u64 64) u128 128),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,(R u57 Z2927 57),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u23 Z1189 23),(R Z5745 u103 103),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7185,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R Z3103 u128 128),Z4688⟩⟩,⟨⟨⟨(R u23 (R u15 Z301 15) 23),Z5190,(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1659,Z6014,Z1659,Z1659⟩,⟨Z2677,(R (R Z7487 u64 64) u128 128),Z2677,Z2677⟩,Z3575⟩,⟨⟨(R u15 Z713 15),(R (R Z5424 u91 91) u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u38 Z1948 38),(R (R Z6532 u64 64) u128 128),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u117 Z2781 117),(R (R Z7807 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3806⟩,⟨⟨(R u68 Z1008 68),Z5560,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2226,Z6911,Z2226,Z2226⟩,(R u121 Z2944 121),(R Z4356 u91 91)⟩,⟨⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5800 u112 112),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R u15 Z2416 15),(R Z7238 u94 94),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3183,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5100 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1447,Z5831,Z1447,Z1447⟩,⟨Z2469,Z7287,Z2469,Z2469⟩,Z3324⟩,⟨⟨(R u68 Z372 68),(R Z5337 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1815,Z6226,Z1815,Z1815⟩,⟨Z2710,(R (R Z7626 u64 64) u128 128),Z2710,Z2710⟩,Z3671⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5480 u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z2039,Z6661,Z2039,Z2039⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z7848 u64 64) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,Z3862⟩,⟨⟨Z1088,Z5581,Z1088,Z1088⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z6970 u64 64) u128 128),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u57 Z3010 57),(R Z4536 u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5143 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1518,(R Z5847 u112 112),Z1518,Z1518⟩,⟨Z2585,(R Z7359 u94 94),Z2585,Z2585⟩,Z3425⟩,⟨⟨(R u4 Z563 4),(R Z5392 u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1854 68),Z6334,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z7712,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3730⟩,⟨⟨(R Z913 u66 66),(R Z5498 u91 91),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6730 u64 64) u128 128),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z2908,Z3886⟩,⟨⟨(R u23 Z1134 23),(R Z5730 u103 103),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2344,(R (R Z7026 u64 64) u128 128),Z2344,Z2344⟩,(R Z3073 u64 64),Z4648⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5174 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1583 96),Z5868,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2660,(R Z7444 u94 94),Z2660,Z2660⟩,Z3540⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z5408 u90 90),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u38 Z1925 38),Z6434,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2753,(R Z7763 u94 94),Z2753,Z2753⟩,Z3780⟩,⟨⟨(R u4 Z976 4),(R Z5539 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2196,Z6871,Z2196,Z2196⟩,(R u121 Z2931 121),(R Z4303 u90 90)⟩,⟨⟨Z1221,(R Z5750 u103 103),Z1221,Z1221⟩,⟨Z2404,Z7193,Z2404,Z2404⟩,(R u57 (R u53 Z3116 53) 57),Z4708⟩⟩,⟨⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z5316 u90 90) u91 91) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u65 Z1698 65),Z6038,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2690,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2690,Z2690⟩,Z3583⟩,⟨⟨(R u15 Z717 15),(R Z5428 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1984,(R Z6562 u94 94),Z1984,Z1984⟩,⟨(R u117 Z2788 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3826⟩,⟨⟨(R u68 Z1015 68),Z5564,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2237,Z6917,Z2237,Z2237⟩,(R u57 Z2948 57),(R Z4364 u91 91)⟩,⟨⟨(R Z1312 u10 10),Z5809,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R u15 Z2420 15),(R Z7250 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R (R Z3208 u94 94) u128 128),(R (R Z5077 u90 90) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5084 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1364,Z5816,Z1364,Z1364⟩,⟨(R (R Z2450 u79 79) u112 112),Z7259,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z5323 u90 90) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1741,Z6077,Z1741,Z1741⟩,⟨Z2697,(R (R Z7577 u64 64) u128 128),Z2697,Z2697⟩,Z3593⟩,⟨⟨(R u15 Z722 15),(R (R Z5459 u91 91) u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2000,(R (R Z6626 u64 64) u128 128),Z2000,Z2000⟩,⟨(R u53 Z2809 53),(R (R Z7831 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3832⟩,⟨⟨(R u53 Z1032 53),(R Z5569 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2242,(R (R Z6931 u64 64) u128 128),Z2242,Z2242⟩,(R u121 Z2973 121),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5108 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1472,Z5836,Z1472,Z1472⟩,⟨(R Z2479 u64 64),(R Z7297 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3341⟩,⟨⟨(R u1 Z398 1),(R (R Z5369 u90 90) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u4 Z1827 4),(R (R Z6292 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2717,(R (R Z7642 u64 64) u128 128),Z2717,Z2717⟩,Z3682⟩,⟨⟨(R u65 Z849 65),(R Z5486 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2055,Z6677,Z2055,Z2055⟩,Z2882,Z3875⟩,⟨⟨Z1101,Z5586,Z1101,Z1101⟩,⟨Z2316,(R Z6997 u94 94),Z2316,Z2316⟩,(R u57 Z3015 57),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5158 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1553,(R Z5852 u112 112),Z1553,Z1553⟩,⟨Z2608,(R (R Z7387 u64 64) u128 128),Z2608,Z2608⟩,Z3471⟩,⟨⟨(R u78 Z633 78),(R (R Z5397 u90 90) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u68 Z1863 68),(R Z6362 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R (R Z7729 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3739⟩,⟨⟨(R u23 Z924 23),(R Z5504 u91 91),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u106 Z2164 106),Z6798,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z2916 57),Z4172⟩,⟨⟨(R u23 Z1153 23),(R (R Z5735 u103 103) u112 112),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u38 Z2350 38),(R (R Z7035 u64 64) u128 128),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3088,(R Z4661 u112 112)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z5179,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1649 96),Z5954,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2666,(R (R Z7460 u64 64) u128 128),Z2666,Z2666⟩,Z3548⟩,⟨⟨(R u15 Z706 15),(R Z5414 u90 90),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u38 Z1933 38),Z6481,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u53 Z2758 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3789⟩,⟨⟨(R u4 Z987 4),Z5553,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2214,(R (R Z6882 u64 64) u128 128),Z2214,Z2214⟩,(R u121 Z2936 121),(R Z4316 u91 91)⟩,⟨⟨(R u96 Z1228 96),Z5793,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2409,Z7211,Z2409,Z2409⟩,(R u121 (R u117 Z3148 117) 121),Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5088 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1403,(R Z5821 u112 112),Z1403,Z1403⟩,⟨Z2455,(R (R Z7271 u64 64) u128 128),Z2455,Z2455⟩,Z3257⟩,⟨⟨(R u4 Z351 4),(R (R Z5329 u90 90) u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1765,Z6174,Z1765,Z1765⟩,⟨Z2701,(R Z7594 u94 94),Z2701,Z2701⟩,Z3601⟩,⟨⟨(R u15 Z728 15),(R (R Z5463 u91 91) u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2030,Z6642,Z2030,Z2030⟩,⟨(R u53 (R u23 Z2819 23) 53),Z7837,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3840⟩,⟨⟨(R u117 Z1059 117),Z5574,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2264 u42 42),Z6937,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 (R u106 Z2978 106) 121),Z4416⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5112,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1496 u94 94),(R Z5840 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7304,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3355⟩,⟨⟨(R u15 Z512 15),(R Z5382 u90 90),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u4 Z1834 4),Z6302,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3688⟩,⟨⟨Z864,(R (R Z5491 u91 91) u112 112),Z864,Z864⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R Z6688 u64 64) u128 128),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,Z2895,Z3879⟩,⟨⟨(R Z1123 u94 94),(R Z5721 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2321,Z7006,Z2321,Z2321⟩,(R u121 Z3036 121),Z4616⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5165 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u23 (R u15 Z1567 15) 23),Z5858,(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2623,(R (R Z7396 u64 64) u128 128),Z2623,Z2623⟩,Z3493⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R Z5401 u90 90) u112 112),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R (R Z6400 u64 64) u128 128),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u117 Z2744 117),(R Z7737 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3759⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5508 u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6826,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,(R u57 Z2921 57),(R Z4281 u90 90)⟩,⟨⟨(R u23 Z1183 23),(R Z5741 u103 103),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R u106 Z2380 106),Z7179,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R Z3100 u128 128),(R Z4668 u112 112)⟩⟩,⟨⟨⟨Z281,Z5183,Z281,Z281⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5990 u94 94),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2672,(R (R Z7482 u64 64) u128 128),Z2672,Z2672⟩,Z3568⟩,⟨⟨(R u15 Z710 15),(R (R Z5420 u91 91) u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u38 Z1942 38),Z6498,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u53 Z2762 53),(R (R Z7796 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3801⟩,⟨⟨(R u68 Z1002 68),Z5557,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2221,(R Z6907 u94 94),Z2221,Z2221⟩,(R u121 Z2940 121),(R Z4352 u91 91)⟩,⟨⟨(R u57 Z1242 57),(R Z5797 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2413,Z7235,Z2413,Z2413⟩,(R Z3180 u64 64),Z4727⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z5096 u91 91),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R Z1420 u32 32),Z5828,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2463,Z7280,Z2463,Z2463⟩,(R Z3261 u128 128)⟩,⟨⟨(R u68 Z365 68),(R Z5334 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1805,Z6214,Z1805,Z1805⟩,⟨Z2706,(R (R Z7617 u64 64) u128 128),Z2706,Z2706⟩,Z3635⟩,⟨⟨(R u15 Z765 15),(R Z5477 u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2035,(R (R Z6652 u64 64) u128 128),Z2035,Z2035⟩,⟨(R u117 Z2833 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3859⟩,⟨⟨Z1076,Z5578,Z1076,Z1076⟩,⟨(R u106 Z2271 106),(R (R Z6945 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u57 Z3001 57),(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5140 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1505,(R Z5844 u112 112),Z1505,Z1505⟩,⟨Z2576,(R (R Z7342 u64 64) u128 128),Z2576,Z2576⟩,Z3376⟩,⟨⟨(R u4 Z551 4),(R Z5388 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1848 68),Z6322,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R (R Z7684 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3721⟩,⟨⟨Z897,(R Z5495 u91 91),Z897,Z897⟩,⟨(R u57 Z2095 57),(R (R Z6708 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2904,Z3883⟩,⟨⟨(R Z1127 u94 94),(R (R Z5725 u103 103) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2334,(R (R Z7021 u64 64) u128 128),Z2334,Z2334⟩,Z3052,(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5171,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u23 Z1571 23),Z5864,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2645,(R (R Z7433 u64 64) u128 128),Z2645,Z2645⟩,Z3536⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R Z5405 u90 90),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u117 Z1914 117),Z6422,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3775⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5536 u103 103),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u106 Z2183 106),Z6860,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 Z2928 57),(R Z4292 u90 90)⟩,⟨⟨(R u23 Z1192 23),(R Z5747 u103 103),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z2401,(R (R Z7187 u64 64) u128 128),Z2401,Z2401⟩,(R Z3104 u128 128),Z4692⟩⟩,⟨⟨⟨(R (R Z328 u79 79) u87 87),Z5191,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u1 Z1663 1),(R (R Z6026 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,(R (R Z7488 u64 64) u128 128),Z2680,Z2680⟩,Z3577⟩,⟨⟨(R u15 Z714 15),(R Z5425 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u38 Z1949 38),(R Z6546 u94 94),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u117 Z2783 117),Z7812,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3808⟩,⟨⟨(R u68 Z1010 68),Z5561,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2232,Z6913,Z2232,Z2232⟩,(R u121 Z2945 121),(R Z4357 u91 91)⟩,⟨⟨Z1299,(R Z5801 u112 112),Z1299,Z1299⟩,⟨(R u15 Z2417 15),Z7245,(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R Z3205 u128 128),Z4732⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5101 u91 91),Z88,Z88⟩,⟨Z1455,Z5832,Z1455,Z1455⟩,⟨Z2472,Z7288,Z2472,Z2472⟩,Z3331⟩,⟨⟨(R u68 Z373 68),(R Z5338 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1816 u103 103),(R (R Z6230 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2713,Z7627,Z2713,Z2713⟩,Z3672⟩,⟨⟨Z811,(R (R Z5481 u91 91) u112 112),Z811,Z811⟩,⟨(R u38 Z2041 38),(R (R Z6669 u64 64) u128 128),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2859,(R (R Z7850 u64 64) u128 128),Z2859,Z2859⟩,Z3866⟩,⟨⟨Z1090,Z5582,Z1090,Z1090⟩,⟨Z2295,Z6975,Z2295,Z2295⟩,(R u57 Z3011 57),(R Z4540 u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5144 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5848 u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2597,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2597,Z2597⟩,Z3462⟩,⟨⟨(R u4 Z564 4),(R Z5393 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1857 68),Z6342,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),Z7714,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z5499 u91 91),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6761,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z2909 u128 128),(R Z4148 u103 103)⟩,⟨⟨(R u23 Z1135 23),(R Z5731 u103 103),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2345,Z7028,Z2345,Z2345⟩,(R Z3074 u64 64),(R Z4649 u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5175 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5869,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2661,(R Z7449 u94 94),Z2661,Z2661⟩,Z3542⟩,⟨⟨(R u78 (R u74 Z691 74) 78),(R Z5409 u90 90),(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨(R u38 Z1926 38),(R (R Z6446 u64 64) u128 128),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u53 Z2754 53),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3783⟩,⟨⟨(R u4 Z978 4),(R Z5540 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2198,Z6872,Z2198,Z2198⟩,(R u121 Z2932 121),(R Z4304 u90 90)⟩,⟨⟨(R u96 Z1222 96),(R Z5751 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u15 Z2405 15),Z7196,(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R u57 (R u53 Z3122 53) 57),Z4709⟩⟩,⟨⟨⟨Z334,(R (R Z5318 u90 90) u91 91),Z334,Z334⟩,⟨(R u65 Z1700 65),Z6042,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2691,(R (R Z7551 u64 64) u128 128),Z2691,Z2691⟩,Z3585⟩,⟨⟨(R u15 Z718 15),(R Z5429 u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1986,(R (R (R Z6565 u64 64) u94 94) u128 128),Z1986,Z1986⟩,⟨(R Z2805 u102 102),Z7824,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3827⟩,⟨⟨(R u68 Z1016 68),Z5565,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2238,Z6923,Z2238,Z2238⟩,(R u57 Z2950 57),(R Z4368 u91 91)⟩,⟨⟨(R Z1313 u10 10),Z5811,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u15 Z2421 15),(R Z7252 u94 94),(R u15 Z2421 15),(R u15 Z2421 15)⟩,(R Z3209 u94 94),(R Z5079 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25737 ok25737)
